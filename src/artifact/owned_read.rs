//! Sequence allocation before reading an owned byte range.

macro_rules! reserve_empty {
    ($empty:expr, |$bytes:ident| $reserve:expr) => {{
        let mut $bytes = $empty;
        $reserve?;
        Ok($bytes)
    }};
}
pub(super) use reserve_empty;

macro_rules! read_owned {
    ($count:expr, $range_error:expr, |$len:ident| $reserve:expr,
        |$bytes:ident| $read:expr) => {{
        let Ok($len) = usize::try_from($count) else {
            return Err($range_error);
        };
        let mut $bytes = $reserve?;
        $read?;
        Ok($bytes)
    }};
}
pub(super) use read_owned;
