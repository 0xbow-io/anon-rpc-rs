pub(crate) const RECURSION_LIMIT: u16 = 128;

pub(crate) const DEPTH_MAX: u16 = RECURSION_LIMIT - 1;

pub(crate) const WALK_INLINE: usize = 16;

pub(crate) const TREE_INLINE: usize = 2;

const _: () = assert!(DEPTH_MAX + 1 == RECURSION_LIMIT);
const _: () = assert!(WALK_INLINE < DEPTH_MAX as usize);
const _: () = assert!(TREE_INLINE <= WALK_INLINE);

pub(crate) struct Stack<T, const INLINE: usize> {
    depth: u16,
    inline: [Option<T>; INLINE],
    spill: Vec<T>,
}

impl<T, const INLINE: usize> Default for Stack<T, INLINE> {
    fn default() -> Self {
        Self {
            depth: 0,
            inline: std::array::from_fn(|_| None),
            spill: Vec::new(),
        }
    }
}

impl<T, const INLINE: usize> Stack<T, INLINE> {
    #[inline]
    pub(crate) const fn depth(&self) -> u16 {
        self.depth
    }

    #[inline]
    pub(crate) fn holds_nothing(&self) -> bool {
        self.depth == 0 && self.spill.capacity() == 0
    }

    #[inline]
    pub(crate) const fn is_full(&self) -> bool {
        self.depth == DEPTH_MAX
    }

    #[inline]
    pub(crate) fn push(&mut self, frame: T) {
        assert!(
            self.depth < DEPTH_MAX,
            "a walk opened a container past the depth bound"
        );
        let index = usize::from(self.depth);
        if let Some(slot) = self.inline.get_mut(index) {
            assert!(slot.is_none(), "an open inline frame was overwritten");
            assert!(
                self.spill.is_empty(),
                "the stack spilled below its inline frames"
            );
            *slot = Some(frame);
        } else {
            assert_eq!(self.spill.len() + INLINE, index);
            self.spill.push(frame);
        }
        self.depth += 1;
    }

    #[inline]
    pub(crate) fn pop(&mut self) -> Option<T> {
        if self.depth == 0 {
            return None;
        }
        let top = self.depth - 1;
        let index = usize::from(top);
        let frame = if let Some(slot) = self.inline.get_mut(index) {
            assert!(
                self.spill.is_empty(),
                "an inline frame closed under a spilled one"
            );
            slot.take()
        } else {
            assert_eq!(self.spill.len() + INLINE, index + 1);
            self.spill.pop()
        };
        assert!(frame.is_some(), "an open frame was missing");
        self.depth = top;
        frame
    }

    #[inline]
    pub(crate) fn last_mut(&mut self) -> Option<&mut T> {
        if self.depth == 0 {
            return None;
        }
        let top = usize::from(self.depth - 1);
        match self.inline.get_mut(top) {
            Some(Some(frame)) => Some(frame),
            Some(None) => None,
            None => self.spill.get_mut(top - INLINE),
        }
    }
}
