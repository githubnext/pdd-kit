//! Which text names one entry of a folder, for the writes `pdd-kit tool verus scaffold` makes one name at a time
//! through folder handles. Verus proves this function. It decides by the name's bytes alone: a name it accepts may
//! still be one a file system refuses.

use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

/// A byte that no name of one folder entry may hold: `/` and NUL everywhere, and on Windows also `\` and `:`, which
/// names a stream of a file.
pub open spec fn refused_byte(byte: u8, windows: bool) -> bool {
    byte == 0x2f || byte == 0 || (windows && (byte == 0x5c || byte == 0x3a))
}

/// Whether the bytes `name` name one entry of a folder: not empty, not `.` or `..`, with no refused byte, and on
/// Windows with no `.` or space at the end, which Windows' own path handling drops but an open relative to a folder
/// handle keeps.
pub open spec fn names_one_entry(name: Seq<u8>, windows: bool) -> bool {
    &&& name.len() > 0
    &&& !(name.len() == 1 && name[0] == 0x2e)
    &&& !(name.len() == 2 && name[0] == 0x2e && name[1] == 0x2e)
    &&& forall|i: int| 0 <= i < name.len() ==> !refused_byte(#[trigger] name[i], windows)
    &&& !(windows && (name[name.len() - 1] == 0x2e || name[name.len() - 1] == 0x20))
}

/// Whether `part` names one entry of a folder, under Windows' rules when `windows` is set. `part` is read as its UTF-8
/// bytes.
pub fn is_one_name(part: &str, windows: bool) -> (r: bool)
    ensures
        // The one-name rule accepts a name only when it is one entry of a folder: not empty, . or .., with no / or NUL, and on Windows with no \ or : and no . or space at its end
        r == names_one_entry(part.spec_bytes(), windows),
{
    let bytes = part.as_bytes();
    let len = bytes.len();
    if len == 0 || (len == 1 && bytes[0] == b'.') || (len == 2 && bytes[0] == b'.' && bytes[1] == b'.') {
        return false;
    }
    let mut at = 0;
    while at < len
        invariant
            bytes@ == part.spec_bytes(),
            len == bytes@.len(),
            at <= len,
            forall|i: int| 0 <= i < at ==> !refused_byte(#[trigger] bytes@[i], windows),
        decreases len - at,
    {
        let byte = bytes[at];
        if byte == b'/' || byte == 0 || (windows && (byte == b'\\' || byte == b':')) {
            return false;
        }
        at += 1;
    }
    !(windows && (bytes[len - 1] == b'.' || bytes[len - 1] == b' '))
}

} // verus!

#[cfg(test)]
mod spots {
    use super::*;
    use vstd::pervasive::runtime_assert;
    #[cfg(verus_only)]
    use vstd::string::{is_ascii, is_ascii_spec_bytes};

    verus! {

    /// pdd_spot: a plain name is one entry everywhere.
    #[test]
    fn spot_plain_name() {
        proof {
            broadcast use is_ascii_spec_bytes;
            reveal_strlit("Cargo.toml");
            assert("Cargo.toml"@ =~= seq!['C', 'a', 'r', 'g', 'o', '.', 't', 'o', 'm', 'l']);
            assert(is_ascii("Cargo.toml"));
            assert("Cargo.toml".spec_bytes() =~= seq![0x43u8, 0x61u8, 0x72u8, 0x67u8, 0x6fu8, 0x2eu8, 0x74u8, 0x6fu8, 0x6du8, 0x6cu8]);
        }
        runtime_assert(is_one_name("Cargo.toml", false));
        runtime_assert(is_one_name("Cargo.toml", true));
    }

    /// pdd_spot: a name that starts with a dot or holds two dots inside is one entry.
    #[test]
    fn spot_dots_inside_a_name() {
        proof {
            broadcast use is_ascii_spec_bytes;
            reveal_strlit(".gitignore");
            assert(".gitignore"@ =~= seq!['.', 'g', 'i', 't', 'i', 'g', 'n', 'o', 'r', 'e']);
            assert(is_ascii(".gitignore"));
            assert(".gitignore".spec_bytes() =~= seq![0x2eu8, 0x67u8, 0x69u8, 0x74u8, 0x69u8, 0x67u8, 0x6eu8, 0x6fu8, 0x72u8, 0x65u8]);
            reveal_strlit("a..b");
            assert("a..b"@ =~= seq!['a', '.', '.', 'b']);
            assert(is_ascii("a..b"));
            assert("a..b".spec_bytes() =~= seq![0x61u8, 0x2eu8, 0x2eu8, 0x62u8]);
        }
        runtime_assert(is_one_name(".gitignore", true));
        runtime_assert(is_one_name("a..b", true));
    }

    /// pdd_spot: empty, . and .. aren't entries anywhere.
    #[test]
    fn spot_empty_dot_and_dot_dot() {
        proof {
            broadcast use is_ascii_spec_bytes;
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
            assert(is_ascii(""));
            assert("".spec_bytes() =~= Seq::<u8>::empty());
            reveal_strlit(".");
            assert("."@ =~= seq!['.']);
            assert(is_ascii("."));
            assert(".".spec_bytes() =~= seq![0x2eu8]);
            reveal_strlit("..");
            assert(".."@ =~= seq!['.', '.']);
            assert(is_ascii(".."));
            assert("..".spec_bytes() =~= seq![0x2eu8, 0x2eu8]);
        }
        runtime_assert(!is_one_name("", false));
        runtime_assert(!is_one_name(".", false));
        runtime_assert(!is_one_name("..", false));
    }

    /// pdd_refute: .. doesn't name one entry.
    #[cfg(pdd_refute = "dot_dot_is_a_name")]
    #[test]
    fn refute_dot_dot_is_a_name() {
        proof {
            broadcast use is_ascii_spec_bytes;
            reveal_strlit("..");
            assert(".."@ =~= seq!['.', '.']);
            assert(is_ascii(".."));
            assert("..".spec_bytes() =~= seq![0x2eu8, 0x2eu8]);
        }
        runtime_assert(is_one_name("..", false));
    }

    /// pdd_spot: a slash makes two names, on every system.
    #[test]
    fn spot_slash_is_refused() {
        proof {
            broadcast use is_ascii_spec_bytes;
            reveal_strlit("a/b");
            assert("a/b"@ =~= seq!['a', '/', 'b']);
            assert(is_ascii("a/b"));
            assert("a/b".spec_bytes() =~= seq![0x61u8, 0x2fu8, 0x62u8]);
        }
        runtime_assert(!is_one_name("a/b", false));
        runtime_assert(!is_one_name("a/b", true));
    }

    /// pdd_refute: a name with a slash isn't one entry.
    #[cfg(pdd_refute = "slash_is_a_name")]
    #[test]
    fn refute_slash_is_a_name() {
        proof {
            broadcast use is_ascii_spec_bytes;
            reveal_strlit("a/b");
            assert("a/b"@ =~= seq!['a', '/', 'b']);
            assert(is_ascii("a/b"));
            assert("a/b".spec_bytes() =~= seq![0x61u8, 0x2fu8, 0x62u8]);
        }
        runtime_assert(is_one_name("a/b", false));
    }

    /// pdd_spot: a NUL byte is refused on every system.
    #[test]
    fn spot_nul_is_refused() {
        proof {
            broadcast use is_ascii_spec_bytes;
            reveal_strlit("a\0b");
            assert("a\0b"@ =~= seq!['a', '\0', 'b']);
            assert(is_ascii("a\0b"));
            assert("a\0b".spec_bytes() =~= seq![0x61u8, 0x00u8, 0x62u8]);
        }
        runtime_assert(!is_one_name("a\0b", false));
    }

    /// pdd_spot: a backslash and a colon are one entry outside Windows, and refused on Windows.
    #[test]
    fn spot_backslash_and_colon_depend_on_windows() {
        proof {
            broadcast use is_ascii_spec_bytes;
            reveal_strlit("a\\b");
            assert("a\\b"@ =~= seq!['a', '\\', 'b']);
            assert(is_ascii("a\\b"));
            assert("a\\b".spec_bytes() =~= seq![0x61u8, 0x5cu8, 0x62u8]);
            reveal_strlit("c:");
            assert("c:"@ =~= seq!['c', ':']);
            assert(is_ascii("c:"));
            assert("c:".spec_bytes() =~= seq![0x63u8, 0x3au8]);
        }
        runtime_assert(is_one_name("a\\b", false));
        runtime_assert(!is_one_name("a\\b", true));
        runtime_assert(is_one_name("c:", false));
        runtime_assert(!is_one_name("c:", true));
    }

    /// pdd_refute: on Windows a colon, which names a stream, isn't one entry.
    #[cfg(pdd_refute = "windows_stream_is_a_name")]
    #[test]
    fn refute_windows_stream_is_a_name() {
        proof {
            broadcast use is_ascii_spec_bytes;
            reveal_strlit("file.rs:stream");
            assert("file.rs:stream"@ =~= seq!['f', 'i', 'l', 'e', '.', 'r', 's', ':', 's', 't', 'r', 'e', 'a', 'm']);
            assert(is_ascii("file.rs:stream"));
            assert("file.rs:stream".spec_bytes() =~= seq![0x66u8, 0x69u8, 0x6cu8, 0x65u8, 0x2eu8, 0x72u8, 0x73u8, 0x3au8, 0x73u8, 0x74u8, 0x72u8, 0x65u8, 0x61u8, 0x6du8]);
        }
        runtime_assert(is_one_name("file.rs:stream", true));
    }

    /// pdd_spot: a trailing dot or space is refused on Windows only.
    #[test]
    fn spot_trailing_dot_and_space_on_windows() {
        proof {
            broadcast use is_ascii_spec_bytes;
            reveal_strlit("name.");
            assert("name."@ =~= seq!['n', 'a', 'm', 'e', '.']);
            assert(is_ascii("name."));
            assert("name.".spec_bytes() =~= seq![0x6eu8, 0x61u8, 0x6du8, 0x65u8, 0x2eu8]);
            reveal_strlit("name ");
            assert("name "@ =~= seq!['n', 'a', 'm', 'e', ' ']);
            assert(is_ascii("name "));
            assert("name ".spec_bytes() =~= seq![0x6eu8, 0x61u8, 0x6du8, 0x65u8, 0x20u8]);
        }
        runtime_assert(!is_one_name("name.", true));
        runtime_assert(!is_one_name("name ", true));
        runtime_assert(is_one_name("name.", false));
        runtime_assert(is_one_name("name ", false));
    }

    /// pdd_refute: on Windows a name ending in a dot isn't one entry.
    #[cfg(pdd_refute = "windows_trailing_dot_is_a_name")]
    #[test]
    fn refute_windows_trailing_dot_is_a_name() {
        proof {
            broadcast use is_ascii_spec_bytes;
            reveal_strlit("name.");
            assert("name."@ =~= seq!['n', 'a', 'm', 'e', '.']);
            assert(is_ascii("name."));
            assert("name.".spec_bytes() =~= seq![0x6eu8, 0x61u8, 0x6du8, 0x65u8, 0x2eu8]);
        }
        runtime_assert(is_one_name("name.", true));
    }

    } // verus!
}
