//! Files that pdd-kit writes in a repository, reached one name at a time through directory handles.
//!
//! A [`ContainedFolder`] binds the folder the walks start from, `from` (the repository's top, which may be the person's
//! own link to their checkout), once: its path is opened, following such a link, when the folder is opened, and every
//! later write walks from that handle, never from the path again. Each folder below it is opened by its name in the
//! folder before it, through that folder's handle, without following a symbolic link: the name is opened as itself and
//! refused when the system reports a symbolic link there, which on Windows is a reparse point whose tag is a name
//! surrogate, such as a symbolic link or a junction (any other reparse point is opened as itself, never traversed). The
//! file is opened, or created, the same way. Every handle of a walk stays open until its write is done. So a folder that
//! another process swaps for a link, before or while pdd-kit writes, can't redirect the write: a link already in place
//! is refused, and one made later is never looked up, since the open handles already name the real folders. On Windows
//! the folders are also held open without `FILE_SHARE_DELETE`, so they can't be renamed or deleted while the handles are
//! open.

use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use cap_fs_ext::{DirExt, FollowSymlinks, OpenOptionsFollowExt};
use cap_std::ambient_authority;
use cap_std::fs::{Dir, File, OpenOptions};
use napi::bindgen_prelude::Function;
use napi::{Error, Result};
use napi_derive::napi;
use pdd_kit_natives_kernel::contained::is_one_name;

/// Why an edit left its file as it was: the file can't be written, though it reads.
#[napi(object)]
pub struct WriteRefusal {
    /// The system's error code as Node names it: `EACCES`, `EPERM` or `EROFS`.
    pub code: String,
    pub message: String,
}

/// What an edit did: `text` is what the edit returned, and `refused` is set when it changed the text but the file
/// can't be written, so nothing was written.
#[napi(object)]
pub struct ContainedEdit {
    pub text: Option<String>,
    pub refused: Option<WriteRefusal>,
}

/// `part` as a path of one name, when [`is_one_name`] says it is one.
fn name(part: &str) -> io::Result<&Path> {
    if is_one_name(part, cfg!(windows)) {
        Ok(Path::new(part))
    } else {
        Err(io::Error::new(io::ErrorKind::InvalidInput, format!("\"{part}\" isn't one name in a folder")))
    }
}

/// The folders a walk has entered below its bound folder, each opened through the one before and none through a link.
struct Walk<'a> {
    /// The bound folder the walk starts from.
    root: &'a Dir,
    /// Each folder's handle below `root`; kept open until the walk is dropped.
    folders: Vec<Dir>,
    /// Where the walk is, for messages.
    at: PathBuf,
}

impl Walk<'_> {
    fn last(&self) -> &Dir {
        self.folders.last().unwrap_or(self.root)
    }

    /// Opens the folder `part` inside the walk's last folder, without following a link there.
    fn enter(&mut self, part: &str, create: bool, target: &Path) -> Result<()> {
        let part = name(part).map_err(|error| Error::from_reason(error.to_string()))?;
        if create {
            if let Err(error) = self.last().create_dir(part) {
                if error.kind() != io::ErrorKind::AlreadyExists {
                    return Err(failure(&self.at.join(part), error));
                }
            }
        }
        match self.last().open_dir_nofollow(part) {
            Ok(folder) => {
                self.folders.push(folder);
                self.at.push(part);
                Ok(())
            }
            Err(error) => Err(self.refusal(part, target, error)),
        }
    }

    /// Why `part` in the last folder couldn't be opened: a link on the way to `target`, or the system's own error.
    fn refusal(&self, part: &Path, target: &Path, error: io::Error) -> Error {
        let at = self.at.join(part);
        if self.last().symlink_metadata(part).is_ok_and(|found| found.file_type().is_symlink()) {
            Error::from_reason(format!("{} is reached through the symbolic link {}, so nothing was written to it.", target.display(), at.display()))
        } else {
            failure(&at, error)
        }
    }
}

fn failure(path: &Path, error: io::Error) -> Error {
    Error::from_reason(format!("{}: {error}", path.display()))
}

/// The system's error code for a file that can't be written, as Node names it, or none for any other error.
fn write_refused(error: &io::Error) -> Option<&'static str> {
    match error.kind() {
        io::ErrorKind::ReadOnlyFilesystem => Some("EROFS"),
        io::ErrorKind::PermissionDenied if cfg!(windows) || error.raw_os_error() == Some(1) => Some("EPERM"),
        io::ErrorKind::PermissionDenied => Some("EACCES"),
        _ => None,
    }
}

/// Opens the file to edit it, or only to read it when the system refuses the write, with that refusal.
fn open_to_edit(walk: &Walk<'_>, file: &Path, target: &Path) -> Result<(File, Option<WriteRefusal>)> {
    let mut options = OpenOptions::new();
    options.read(true).write(true).follow(FollowSymlinks::No);
    match walk.last().open_with(file, &options) {
        Ok(opened) => Ok((opened, None)),
        Err(error) => {
            let Some(code) = write_refused(&error) else { return Err(walk.refusal(file, target, error)) };
            let refused = WriteRefusal { code: code.to_owned(), message: format!("{}: {error}", target.display()) };
            options.write(false);
            let opened = walk.last().open_with(file, &options).map_err(|error| walk.refusal(file, target, error))?;
            Ok((opened, Some(refused)))
        }
    }
}

/// A folder that pdd-kit writes files below, bound once by a handle. Every write walks from that handle, so the
/// folder's path is never looked up again after [`ContainedFolder::open`].
#[napi]
pub struct ContainedFolder {
    root: Option<Dir>,
    path: PathBuf,
}

#[napi]
impl ContainedFolder {
    /// Binds the folder at `from`, following a link the person made to it, if any, this once.
    #[napi(factory)]
    pub fn open(from: String) -> Result<Self> {
        let root = Dir::open_ambient_dir(&from, ambient_authority()).map_err(|error| failure(Path::new(&from), error))?;
        Ok(ContainedFolder { root: Some(root), path: PathBuf::from(from) })
    }

    /// Lets the folder's handle go; a write after this fails.
    #[napi]
    pub fn close(&mut self) {
        self.root = None;
    }

    /// The folders of `parts` but the last, entered from the bound folder, and the file's name and full path.
    fn walk_to<'p>(&self, parts: &'p [String], create: bool) -> Result<(Walk<'_>, &'p Path, PathBuf)> {
        let root = self.root.as_ref().ok_or_else(|| Error::from_reason(format!("{} is closed, so nothing was written below it.", self.path.display())))?;
        let (file, folders) = parts.split_last().ok_or_else(|| Error::from_reason("no file was named"))?;
        let target = parts.iter().fold(self.path.clone(), |path, part| path.join(part));
        let mut walk = Walk { root, folders: Vec::new(), at: self.path.clone() };
        for part in folders {
            walk.enter(part, create, &target)?;
        }
        let file = name(file).map_err(|error| Error::from_reason(error.to_string()))?;
        Ok((walk, file, target))
    }

    /// Creates the file `parts` names below the folder, with every missing folder on the way, and writes `text` to it,
    /// unless something is already there under its name, even a link: false then. A folder on the way that is a link is
    /// refused.
    #[napi]
    pub fn write_new(&self, parts: Vec<String>, text: String) -> Result<bool> {
        let (walk, file, target) = self.walk_to(&parts, true)?;
        let mut options = OpenOptions::new();
        options.write(true).create_new(true).follow(FollowSymlinks::No);
        let mut created = match walk.last().open_with(file, &options) {
            Ok(created) => created,
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => return Ok(false),
            Err(error) => return Err(walk.refusal(file, &target, error)),
        };
        created.write_all(text.as_bytes()).map_err(|error| failure(&target, error))?;
        Ok(true)
    }

    /// Edits the regular file `parts` names below the folder through one handle: `change` gets its text and returns the
    /// new text, or nothing to leave it. A file that can't be written still reads, and is refused only when the edit
    /// changes it.
    #[napi]
    pub fn edit(&self, parts: Vec<String>, change: Function<'_, String, Option<String>>) -> Result<ContainedEdit> {
        let (walk, file, target) = self.walk_to(&parts, false)?;
        let (mut opened, refused) = open_to_edit(&walk, file, &target)?;
        if !opened.metadata().map_err(|error| failure(&target, error))?.is_file() {
            return Err(Error::from_reason(format!("{} isn't a file, so nothing was written to it.", target.display())));
        }
        let mut bytes = Vec::new();
        opened.read_to_end(&mut bytes).map_err(|error| failure(&target, error))?;
        let text = String::from_utf8(bytes).map_err(|_| Error::from_reason(format!("{} isn't UTF-8 text, so nothing was written to it.", target.display())))?;
        let edited = change.call(text.clone())?;
        match edited.as_deref() {
            Some(changed) if changed != text => {
                if refused.is_some() {
                    return Ok(ContainedEdit { text: edited, refused });
                }
                opened.set_len(0).map_err(|error| failure(&target, error))?;
                opened.seek(SeekFrom::Start(0)).map_err(|error| failure(&target, error))?;
                opened.write_all(changed.as_bytes()).map_err(|error| failure(&target, error))?;
                Ok(ContainedEdit { text: edited, refused: None })
            }
            _ => Ok(ContainedEdit { text: edited, refused: None }),
        }
    }
}
