pub struct T;
pub struct G<A, B>(A, B);
pub struct C<const N: usize>;
pub const SIZE: usize = 4;
pub trait Tag<K: ?Sized> {}

pub mod held { pub type Bytes = Vec<u8>; }
use held::Bytes;
type Nested = (Bytes, [u8; 3]);
type Lent = &'static mut [u8];
type Pair = G<u8, bool>;
type Unit = ();
type Many = C<4>;
type Sizes = [u8; SIZE];
type Sum = C<{ 1 + 3 }>;
type Call = fn(u8) -> u8;
type Item = <Vec<u8> as IntoIterator>::Item;
type Of<A> = Vec<A>;
type Object = Box<dyn Fn(u8) -> bool>;

impl Tag<Bytes> for T {}
impl Tag<Nested> for T {}
impl Tag<Lent> for T {}
impl Tag<Pair> for T {}
impl Tag<Unit> for T {}
impl Tag<Many> for T {}
impl Tag<Sizes> for T {}
impl Tag<Sum> for T {}
impl Tag<Call> for T {}
impl Tag<Item> for T {}
impl Tag<Of<u8>> for T {}
impl Tag<Object> for T {}
pub fn body() {
    struct G<A, B>(A, B);
    type Inner = G<u8, bool>;
    impl Tag<Inner> for T {}
}
