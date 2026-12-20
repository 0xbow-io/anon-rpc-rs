use std::future::poll_fn;
use std::task::Poll;

use poll_loop::{ByteStream, NetError};

pub async fn write_all(stream: &mut dyn ByteStream, mut bytes: &[u8]) -> Result<(), NetError> {
    while !bytes.is_empty() {
        let written = poll_fn(|context| stream.poll_write(context, bytes)).await?;
        assert!(written > 0 && written <= bytes.len());
        bytes = &bytes[written..];
    }
    Ok(())
}

pub async fn exchange(stream: &mut dyn ByteStream, sent: &[u8]) -> Result<Vec<u8>, NetError> {
    let mut received = vec![0_u8; sent.len()];
    let (mut written, mut read) = (0, 0);
    poll_fn(|context| {
        while written < sent.len() {
            match stream.poll_write(context, &sent[written..]) {
                Poll::Ready(Ok(count)) => written += count,
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Pending => break,
            }
        }
        while read < received.len() {
            match stream.poll_read(context, &mut received[read..]) {
                Poll::Ready(Ok(0)) => return Poll::Ready(Err(NetError::Reset)),
                Poll::Ready(Ok(count)) => read += count,
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Pending => break,
            }
        }
        if written == sent.len() && read == received.len() {
            Poll::Ready(Ok(()))
        } else {
            Poll::Pending
        }
    })
    .await?;
    Ok(received)
}
