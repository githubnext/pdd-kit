//! The lock of installing one tool at one version, which the system holds, never pdd-kit's own records of who runs.
//!
//! [`install_lock_try`] takes an exclusive lock on the lock file Node opened, by Node's own file descriptor: `flock` on
//! Linux and macOS, `LockFileEx` on Windows (Rust's `File::try_lock`). On Linux and macOS a lock taken with `flock`
//! belongs to the open file, and stays held for as long as any process holds a descriptor of it: the installer passes
//! its descriptor to each command it runs, so the lock outlives a killed installer for as long as anything the
//! commands started still runs. On Windows the system releases a `LockFileEx` lock when the process that took it ends,
//! inherited handles or not; there, [`install_job_create`] makes a job object that every command is put in before it
//! starts anything ([`install_job_assign`]), which lets no process break away, and kills every process in it when its
//! one handle closes: when the installer ends, killed or not, so does everything its commands started, as the lock is
//! released.

use napi::{Error, Result};
use napi_derive::napi;

/// Takes the exclusive lock on the file Node's descriptor `fd` names, without waiting: whether it took it. False when
/// another open file of it holds the lock.
#[napi]
pub fn install_lock_try(fd: i32) -> Result<bool> {
    let file = borrowed(fd)?;
    match file.try_lock() {
        Ok(()) => Ok(true),
        Err(std::fs::TryLockError::WouldBlock) => Ok(false),
        Err(std::fs::TryLockError::Error(error)) => Err(Error::from_reason(format!("can't lock the install lock file: {error}"))),
    }
}

/// The file Node's descriptor `fd` names, as a `File` that is never closed here: Node closes it.
#[cfg(unix)]
fn borrowed(fd: i32) -> Result<std::mem::ManuallyDrop<std::fs::File>> {
    use std::os::fd::FromRawFd;
    if fd < 0 {
        return Err(Error::from_reason(format!("{fd} isn't a file descriptor")));
    }
    // SAFETY: Node keeps `fd` open while the lock is used, and ManuallyDrop never closes it.
    Ok(std::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(fd) }))
}

/// The file Node's descriptor `fd` names, as a `File` that is never closed here: Node closes it. Node's C runtime is
/// its own, so the handle comes from libuv's `uv_get_osfhandle`, which the Node process exports.
#[cfg(windows)]
fn borrowed(fd: i32) -> Result<std::mem::ManuallyDrop<std::fs::File>> {
    use std::os::windows::io::FromRawHandle;
    use windows_sys::Win32::Foundation::INVALID_HANDLE_VALUE;
    use windows_sys::Win32::System::LibraryLoader::{GetModuleHandleW, GetProcAddress};
    // SAFETY: the Node process's own module, and an exported function of the signature libuv declares.
    let handle = unsafe {
        let node = GetModuleHandleW(std::ptr::null());
        let found = GetProcAddress(node, c"uv_get_osfhandle".as_ptr().cast());
        let Some(found) = found else {
            return Err(Error::from_reason("this process doesn't export libuv's uv_get_osfhandle, which the install lock needs"));
        };
        let get: unsafe extern "C" fn(i32) -> *mut std::ffi::c_void = std::mem::transmute(found);
        get(fd)
    };
    if handle.is_null() || handle == INVALID_HANDLE_VALUE {
        return Err(Error::from_reason(format!("{fd} isn't a file descriptor")));
    }
    // SAFETY: Node keeps the handle open while the lock is used, and ManuallyDrop never closes it.
    Ok(std::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_handle(handle) }))
}

#[cfg(windows)]
mod job {
    use std::collections::HashMap;
    use std::sync::atomic::{AtomicU32, Ordering};
    use std::sync::{Mutex, PoisonError};

    use napi::{Error, Result};
    use windows_sys::Win32::Foundation::{CloseHandle, HANDLE};
    use windows_sys::Win32::System::JobObjects::{
        AssignProcessToJobObject, CreateJobObjectW, JobObjectExtendedLimitInformation, SetInformationJobObject,
        JOBOBJECT_EXTENDED_LIMIT_INFORMATION, JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE,
    };
    use windows_sys::Win32::System::Threading::{OpenProcess, PROCESS_SET_QUOTA, PROCESS_TERMINATE};

    /// Each job made and not yet closed, by the id JavaScript holds. A HANDLE is a pointer, kept as an integer.
    static JOBS: Mutex<Option<HashMap<u32, usize>>> = Mutex::new(None);
    static NEXT: AtomicU32 = AtomicU32::new(1);

    pub fn create() -> Result<u32> {
        // SAFETY: an unnamed job with the default security; its handle is not inheritable.
        let job: HANDLE = unsafe { CreateJobObjectW(std::ptr::null(), std::ptr::null()) };
        if job.is_null() {
            return Err(Error::from_reason(format!("can't make a job object: {}", std::io::Error::last_os_error())));
        }
        // SAFETY: a zeroed limit structure is a valid one; only KILL_ON_JOB_CLOSE is set, so no process breaks away.
        let set = unsafe {
            let mut limits: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = std::mem::zeroed();
            limits.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
            SetInformationJobObject(job, JobObjectExtendedLimitInformation, (&limits as *const JOBOBJECT_EXTENDED_LIMIT_INFORMATION).cast(), std::mem::size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>() as u32)
        };
        if set == 0 {
            let error = std::io::Error::last_os_error();
            // SAFETY: the handle made above.
            unsafe { CloseHandle(job) };
            return Err(Error::from_reason(format!("can't set the job object's limits: {error}")));
        }
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        JOBS.lock().unwrap_or_else(PoisonError::into_inner).get_or_insert_with(HashMap::new).insert(id, job as usize);
        Ok(id)
    }

    pub fn assign(id: u32, pid: u32) -> Result<()> {
        let jobs = JOBS.lock().unwrap_or_else(PoisonError::into_inner);
        let Some(&job) = jobs.as_ref().and_then(|jobs| jobs.get(&id)) else {
            return Err(Error::from_reason(format!("there is no install job {id}")));
        };
        // SAFETY: the rights AssignProcessToJobObject needs; the handle is closed below.
        let process = unsafe { OpenProcess(PROCESS_SET_QUOTA | PROCESS_TERMINATE, 0, pid) };
        if process.is_null() {
            return Err(Error::from_reason(format!("can't open process {pid} to put it in the install's job: {}", std::io::Error::last_os_error())));
        }
        // SAFETY: both handles are open.
        let assigned = unsafe { AssignProcessToJobObject(job as HANDLE, process) };
        let error = std::io::Error::last_os_error();
        // SAFETY: the handle opened above.
        unsafe { CloseHandle(process) };
        if assigned == 0 {
            return Err(Error::from_reason(format!("can't put process {pid} in the install's job: {error}")));
        }
        Ok(())
    }

    pub fn close(id: u32) {
        let job = JOBS.lock().unwrap_or_else(PoisonError::into_inner).as_mut().and_then(|jobs| jobs.remove(&id));
        if let Some(job) = job {
            // SAFETY: the job's one handle, closed once: every process still in it is killed.
            unsafe { CloseHandle(job as HANDLE) };
        }
    }
}

/// Makes the job object an install's commands run in, on Windows; 0 elsewhere, where none is needed.
#[napi]
pub fn install_job_create() -> Result<u32> {
    #[cfg(windows)]
    return job::create();
    #[cfg(not(windows))]
    Ok(0)
}

/// Puts process `pid`, a command an install started and holds at its start, in the install's job `id`, on Windows;
/// nothing elsewhere. Throws when it can't, so the command is never let start outside it.
#[napi]
pub fn install_job_assign(id: u32, pid: u32) -> Result<()> {
    #[cfg(windows)]
    return job::assign(id, pid);
    #[cfg(not(windows))]
    {
        let _ = (id, pid);
        Ok(())
    }
}

/// Closes the install's job `id` on Windows, killing every process still in it; nothing elsewhere.
#[napi]
pub fn install_job_close(id: u32) {
    #[cfg(windows)]
    job::close(id);
    #[cfg(not(windows))]
    let _ = id;
}
