use std::{fs, path::Path, process::Command};

const LOCKFILES_MAX: usize = 256;
const LOCKED: &str = "--locked";

pub fn sync(root: &Path, check: bool) -> Result<bool, String> {
    let listed = tracked(root)?;
    let lockfiles: Vec<&str> = listed.lines().collect();
    if lockfiles.is_empty() || lockfiles.len() > LOCKFILES_MAX {
        return Err(format!(
            "{} Cargo.lock files are tracked, outside 1 to {LOCKFILES_MAX}",
            lockfiles.len()
        ));
    }
    let mut current = true;
    for lockfile in lockfiles {
        if check {
            if !resolves(root, lockfile)? {
                eprintln!("stale: {lockfile} (run `cargo xtask generate`)");
                current = false;
            }
        } else if refresh(root, lockfile)? {
            println!("wrote {lockfile}");
        }
    }
    Ok(current)
}

fn tracked(root: &Path) -> Result<String, String> {
    let output = Command::new("git")
        .args(["ls-files", "--", "*Cargo.lock"])
        .current_dir(root)
        .output()
        .map_err(|e| format!("run git ls-files: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "git ls-files failed:\n{}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    String::from_utf8(output.stdout).map_err(|e| format!("git ls-files: {e}"))
}

fn resolves(root: &Path, lockfile: &str) -> Result<bool, String> {
    let (updated, stderr) = update(root, lockfile, &[LOCKED])?;
    if updated {
        return Ok(true);
    }
    if stderr.contains(LOCKED) {
        return Ok(false);
    }
    Err(format!("cargo update of {lockfile} failed:\n{stderr}"))
}

fn refresh(root: &Path, lockfile: &str) -> Result<bool, String> {
    let path = root.join(lockfile);
    let read = || fs::read(&path).map_err(|e| format!("read {lockfile}: {e}"));
    let before = read()?;
    let (updated, stderr) = update(root, lockfile, &[])?;
    if !updated {
        return Err(format!("cargo update of {lockfile} failed:\n{stderr}"));
    }
    Ok(read()? != before)
}

fn update(root: &Path, lockfile: &str, flags: &[&str]) -> Result<(bool, String), String> {
    let manifest = Path::new(lockfile).with_file_name("Cargo.toml");
    let output = Command::new("cargo")
        .args(["update", "--workspace", "--manifest-path"])
        .arg(&manifest)
        .args(flags)
        .current_dir(root)
        .output()
        .map_err(|e| format!("run cargo update for {}: {e}", manifest.display()))?;
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    Ok((output.status.success(), stderr))
}
