use vstd::prelude::*;

verus! {

pub struct Checked { pub x: u64 }

impl Drop for Checked {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
    }
}

pub struct Held<T> { pub x: T }

impl<T> Drop for Held<T> {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
    }
}

pub struct Ignored { pub x: u64 }

} // verus!

impl Drop for Ignored {
    fn drop(&mut self) {}
}
