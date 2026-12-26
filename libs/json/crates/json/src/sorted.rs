use std::borrow::Cow;

use crate::read::Parser;
use crate::ser::Encode;
use crate::stack::{Stack, WALK_INLINE};

struct Member<'a> {
    key: Cow<'a, str>,
    start: usize,
    end: usize,
}

struct Pending<'a> {
    key: Cow<'a, str>,
    start: usize,
    value_start: usize,
}

enum Open<'a> {
    Array {
        first: bool,
        written: bool,
    },
    Object {
        first: bool,
        mark: usize,
        open: usize,
        pending: Option<Pending<'a>>,
    },
}

enum Started<'a> {
    Written,
    Opened(Open<'a>),
}

enum Key<'a> {
    Member(Pending<'a>),
    End,
}

#[derive(Default)]
struct Pass<'a> {
    members: Vec<Member<'a>>,
    scratch: String,
}

#[must_use]
pub fn encode_sorted<T: Encode + ?Sized>(value: &T) -> String {
    let text = crate::encode_string(value);
    let mut out = String::with_capacity(text.len());
    let mut parser = Parser::new(&text);
    if Pass::default().walk(&mut parser, &mut out).is_none() {
        return text;
    }
    out
}

impl<'a> Pass<'a> {
    fn walk(&mut self, parser: &mut Parser<'a>, out: &mut String) -> Option<()> {
        let base = parser.open_depth();
        let mut stack = Stack::<_, WALK_INLINE>::default();
        match self.start(parser, out)? {
            Started::Opened(frame) => stack.push(frame),
            Started::Written => return Some(()),
        }
        // Bound: each pass reads text, as asserted below, so the text bounds the walk.
        loop {
            let before = parser.position();
            assert!(
                stack.depth() > 0,
                "the outermost container closed without returning"
            );
            let top = stack.last_mut()?;
            let more = match top {
                Open::Array { first, written } => {
                    let more = parser.next_element(first).ok()?;
                    if more && std::mem::replace(written, true) {
                        out.push(',');
                    }
                    more
                }
                Open::Object {
                    first,
                    mark,
                    pending,
                    ..
                } => {
                    self.finish_member(pending.take(), out);
                    match self.member_key(parser, out, first, *mark)? {
                        Key::Member(member) => {
                            *pending = Some(member);
                            true
                        }
                        Key::End => false,
                    }
                }
            };
            if more {
                if let Started::Opened(frame) = self.start(parser, out)? {
                    stack.push(frame);
                }
            } else {
                let frame = stack.pop()?;
                let root = stack.depth() == 0;
                self.close(parser, out, frame)?;
                if root {
                    return Some(());
                }
            }
            assert!(parser.position() > before, "a sort pass read no text");
            assert_eq!(base + stack.depth(), parser.open_depth());
        }
    }

    fn start(&mut self, parser: &mut Parser<'a>, out: &mut String) -> Option<Started<'a>> {
        let opens = parser.peek()?;
        let mark = parser.mark();
        let start = parser.position();
        if opens != b'{' {
            parser.skip_value().ok()?;
            let raw = parser.slice(start, parser.position());
            if opens != b'['
                || !raw
                    .bytes()
                    .any(|byte| matches!(byte, b'{' | b' ' | b'\n' | b'\r' | b'\t'))
            {
                out.push_str(raw);
                return Some(Started::Written);
            }
            parser.reset(mark);
        }
        parser.enter().ok()?;
        if opens == b'[' {
            out.push('[');
            return Some(Started::Opened(Open::Array {
                first: true,
                written: false,
            }));
        }
        let frame = Open::Object {
            first: true,
            mark: self.members.len(),
            open: out.len(),
            pending: None,
        };
        out.push('{');
        Some(Started::Opened(frame))
    }

    fn finish_member(&mut self, pending: Option<Pending<'a>>, out: &str) {
        if let Some(Pending {
            key,
            start,
            value_start,
        }) = pending
        {
            assert!(start < value_start && value_start < out.len());
            self.members.push(Member {
                key,
                start,
                end: out.len(),
            });
        }
    }

    fn member_key(
        &self,
        parser: &mut Parser<'a>,
        out: &mut String,
        first: &mut bool,
        mark: usize,
    ) -> Option<Key<'a>> {
        let before = parser.position();
        let Some(key) = parser.next_key(first).ok()? else {
            return Some(Key::End);
        };
        let key_end = parser.position();
        let written = parser.slice(before, key_end);
        let key_text = written.get(written.find('"')?..)?;
        parser.colon().ok()?;
        if self.members.len() > mark {
            out.push(',');
        }
        let start = out.len();
        out.push_str(key_text);
        out.push(':');
        Some(Key::Member(Pending {
            key,
            start,
            value_start: out.len(),
        }))
    }

    fn close(&mut self, parser: &mut Parser<'a>, out: &mut String, frame: Open<'a>) -> Option<()> {
        match frame {
            Open::Array { .. } => {
                parser.end_array().ok()?;
                out.push(']');
                Some(())
            }
            Open::Object {
                mark,
                open,
                pending,
                ..
            } => {
                assert!(
                    pending.is_none(),
                    "an object closed with a member unwritten"
                );
                parser.end_object().ok()?;
                out.push('}');
                self.sort_members(out, mark, open)
            }
        }
    }

    fn sort_members(&mut self, out: &mut String, mark: usize, open: usize) -> Option<()> {
        assert!(
            mark <= self.members.len(),
            "a container's members start past the last"
        );
        let members = self.members.get_mut(mark..)?;
        let sorted = |pair: &[Member<'_>]| matches!(pair, [left, right] if left.key < right.key);
        if !members.windows(2).all(sorted) {
            members.sort_by(|left, right| left.key.cmp(&right.key));
            self.scratch.clear();
            self.scratch.push('{');
            let runs = members.chunk_by(|left, right| left.key == right.key);
            for (index, run) in runs.enumerate() {
                if index > 0 {
                    self.scratch.push(',');
                }
                let last = run.last()?;
                self.scratch.push_str(out.get(last.start..last.end)?);
            }
            self.scratch.push('}');
            out.truncate(open);
            out.push_str(&self.scratch);
        }
        self.members.truncate(mark);
        Some(())
    }
}
