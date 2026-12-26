use core::cmp::Eq as Same;

pub struct A(*const u8);
impl PartialEq for A { fn eq(&self, _: &A) -> bool { true } }
pub struct Held<T>(T);
type Short = A;
type Long = Held<A>;

mod inner {
    use crate::A as H;
    unsafe impl Send for H {}
    pub trait Pick { type Out; }
}

unsafe impl<T: Send> Sync for Held<T> where Short: ::core::marker::Sized {}

pub fn body() {
    impl Same for Short {}
    let _ = [0; { impl inner::Pick for Long { type Out = u8; } 1 }];
    impl From<<Held<A> as inner::Pick>::Out> for A { fn from(_: u8) -> A { loop {} } }
}

impl<const N: usize> inner::Pick for [A; N] { type Out = Self; }
