use std::future::{Future, poll_fn};
use std::pin::{Pin, pin};
use std::task::Poll;

use channel::oneshot;
use http_url::Url;
use poll_loop::BoxFuture;

use crate::Error;
use crate::client::Conn;
use crate::fetch::{Context, Opened, Origin, Route, connect, handed, open_stream, secure};
use crate::shelf::Freed;

enum First<T> {
    Freed(Box<Conn>),
    Own(T),
}

struct Waiting([Option<Freed>; 2]);

pub(crate) async fn first_free(
    context: &Context,
    route: &Route,
    origin: Origin,
    url: &Url,
) -> Result<Box<Conn>, Error> {
    if !origin.https {
        return connect(context, route, origin, url).await;
    }
    let mut waiting = Waiting([
        context.shelf.want(&origin),
        context.shelf.join_coming(&origin),
    ]);
    let opened = {
        let opening = pin!(open_stream(context, route, &origin, url));
        match first(opening, &mut waiting).await {
            First::Freed(conn) => return Ok(conn),
            First::Own(opened) => opened?,
        }
    };
    let mut securing: BoxFuture<_> = Box::pin(secured(
        context.clone(),
        route.clone(),
        origin.clone(),
        url.clone(),
        opened,
    ));
    let conn = match first(securing.as_mut(), &mut waiting).await {
        First::Freed(conn) => {
            shelve_later(context, &origin, securing);
            return Ok(conn);
        }
        First::Own(conn) => conn?,
    };
    drop(waiting);
    keep_spares(context, route, &origin, url);
    Ok(conn)
}

async fn first<F>(mut own: Pin<&mut F>, waiting: &mut Waiting) -> First<F::Output>
where
    F: Future + ?Sized,
{
    poll_fn(|cx| {
        for freed in &mut waiting.0 {
            if let Some(receiver) = freed.as_mut()
                && let Poll::Ready(answer) = Pin::new(receiver).poll(cx)
            {
                *freed = None;
                if let Ok(conn) = answer {
                    return Poll::Ready(First::Freed(conn));
                }
            }
        }
        own.as_mut().poll(cx).map(First::Own)
    })
    .await
}

fn keep_spares(context: &Context, route: &Route, origin: &Origin, url: &Url) {
    let spares = route.network.name().spares();
    if spares == 0 || sim_canary!("first-call-leaves-no-spare") {
        return;
    }
    // Bound: at most the network's named count of spare connections.
    for _ in context.shelf.spoken_for(origin)..spares {
        let opening = connected(context.clone(), route.clone(), origin.clone(), url.clone());
        shelve_later(context, origin, Box::pin(opening));
    }
}

async fn connected(
    context: Context,
    route: Route,
    origin: Origin,
    url: Url,
) -> Result<Box<Conn>, Error> {
    connect(&context, &route, origin, &url).await
}

async fn secured(
    context: Context,
    route: Route,
    origin: Origin,
    url: Url,
    opened: Opened,
) -> Result<Box<Conn>, Error> {
    secure(&context, &route, origin, &url, opened).await
}

fn shelve_later(context: &Context, origin: &Origin, securing: BoxFuture<Result<Box<Conn>, Error>>) {
    let Some(shelf) = context.shelf.expect(origin) else {
        return;
    };
    let terms = context.terms.clone();
    let kept = context.net.spawn(Box::pin(async move {
        let Ok(mut conn) = securing.await else {
            return;
        };
        let (term, stop) = oneshot::channel();
        if !handed(&terms, term) {
            return;
        }
        conn.term = Some(stop);
        if conn.shelve() {
            drop(shelf.send(conn));
        }
    }));
    drop(kept);
}
