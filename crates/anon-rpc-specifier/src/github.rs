//! GitHub as a resolver: a content-addressed store on an orphan branch, with
//! each bundle at `<hash[0:2]>/<hash[2:]>` (keccak256 hex). The raw URL of
//! such a path can never serve other bytes.
//!
//! The upload uses git plumbing (`hash-object`, `mktree`, `commit-tree`,
//! `update-ref`), so it never touches the working tree, the index or the
//! checked-out branch. `git` runs without a terminal: a missing credential
//! or an unknown host key fails instead of prompting.

use std::{
    io::Write as _,
    process::{Command, Stdio},
};

use serde_json::{Value, json};

use crate::{
    error::{Error, Kind, Result},
    hex,
};

fn git(args: &[&str], input: Option<&[u8]>) -> Result<String> {
    let mut command = Command::new("git");
    command
        .args(args)
        .env("GIT_TERMINAL_PROMPT", "0")
        .stdin(if input.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if std::env::var_os("GIT_SSH_COMMAND").is_none() {
        command.env("GIT_SSH_COMMAND", "ssh -o BatchMode=yes");
    }
    let failed = |message: String| Error::new(Kind::Git, message);
    let mut child = command
        .spawn()
        .map_err(|e| failed(format!("run git: {e}")))?;
    if let (Some(input), Some(mut stdin)) = (input, child.stdin.take()) {
        stdin
            .write_all(input)
            .map_err(|e| failed(format!("git {}: {e}", args[0])))?;
    }
    let output = child
        .wait_with_output()
        .map_err(|e| failed(format!("git {}: {e}", args[0])))?;
    if !output.status.success() {
        return Err(failed(format!(
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }
    Ok(String::from_utf8_lossy(&output.stdout).trim().to_owned())
}

fn try_git(args: &[&str]) -> Option<String> {
    git(args, None).ok()
}

/// The owner and repository of a GitHub remote URL, in SSH or HTTPS form.
pub fn parse_github_remote(url: &str) -> Option<(String, String)> {
    let rest = match url.strip_prefix("git@github.com:") {
        Some(rest) => rest,
        None => {
            let rest = url.strip_prefix("https://github.com/")?;
            rest.strip_suffix('/').unwrap_or(rest)
        }
    };
    let (owner, repo) = rest.split_once('/')?;
    let repo = repo
        .strip_suffix(".git")
        .filter(|r| !r.is_empty())
        .unwrap_or(repo);
    (!owner.is_empty() && !repo.is_empty()).then(|| (owner.to_owned(), repo.to_owned()))
}

pub fn raw_url(owner: &str, repo: &str, branch: &str, hash_hex: &str) -> String {
    format!(
        "https://raw.githubusercontent.com/{owner}/{repo}/{branch}/{}/{}",
        &hash_hex[..2],
        &hash_hex[2..]
    )
}

/// The entries of `tree` as `(name, "mode type id")`.
fn entries(tree: &str) -> Result<Vec<(String, String)>> {
    Ok(git(&["ls-tree", tree], None)?
        .lines()
        .filter_map(|line| line.split_once('\t'))
        .map(|(meta, name)| (name.to_owned(), meta.to_owned()))
        .collect())
}

/// A tree of `entries`, with `name` set to `meta`.
fn mktree(mut entries: Vec<(String, String)>, name: &str, meta: String) -> Result<String> {
    entries.retain(|(entry, _)| entry != name);
    entries.push((name.to_owned(), meta));
    entries.sort();
    let listing: String = entries
        .iter()
        .map(|(name, meta)| format!("{meta}\t{name}\n"))
        .collect();
    git(&["mktree"], Some(listing.as_bytes()))
}

/// Commit `bytes` at its content address on `branch` and push it to
/// `remote`; with `dry_run`, report the push without writing or sending
/// anything.
pub fn upload(
    bytes: &[u8],
    hash: [u8; 32],
    remote: &str,
    branch: &str,
    dry_run: bool,
) -> Result<Value> {
    let hash_hex = hex(&hash)[2..].to_owned();
    let (dir, file) = hash_hex.split_at(2);
    let remote_url = git(&["remote", "get-url", remote], None)?;
    let (owner, repo) = parse_github_remote(&remote_url)
        .ok_or_else(|| Error::new(Kind::Git, format!("{remote} is not a GitHub remote")))?;
    let url = raw_url(&owner, &repo, branch, &hash_hex);
    let refspec = format!("refs/heads/{branch}:refs/heads/{branch}");

    // The freshest view of the branch: remote-tracking after a fetch, else
    // the local branch, else none, for an orphan root commit.
    try_git(&["fetch", remote, branch]);
    let base = try_git(&[
        "rev-parse",
        "--verify",
        &format!("refs/remotes/{remote}/{branch}"),
    ])
    .or_else(|| try_git(&["rev-parse", "--verify", &format!("refs/heads/{branch}")]));
    let blob = if dry_run {
        git(&["hash-object", "--stdin"], Some(bytes))?
    } else {
        git(&["hash-object", "-w", "--stdin"], Some(bytes))?
    };
    let present = base.as_deref().is_some_and(|base| {
        try_git(&["rev-parse", "--verify", &format!("{base}:{dir}/{file}")]).as_deref()
            == Some(blob.as_str())
    });
    let result = json!({
        "url": url,
        "hash": hex(&hash),
        "alreadyPresent": present,
        "remote": remote,
        "branch": branch,
    });
    if dry_run {
        let mut result = result;
        result["planned"] = json!({ "push": format!("git push {remote} {refspec}") });
        return Ok(result);
    }

    let commit = match (&base, present) {
        (Some(base), true) => base.clone(),
        _ => {
            let inner = match &base {
                Some(base)
                    if try_git(&["rev-parse", "--verify", &format!("{base}:{dir}")]).is_some() =>
                {
                    entries(&format!("{base}:{dir}"))?
                }
                _ => Vec::new(),
            };
            let inner = mktree(inner, file, format!("100644 blob {blob}"))?;
            let root = match &base {
                Some(base) => entries(base)?,
                None => Vec::new(),
            };
            let root = mktree(root, dir, format!("040000 tree {inner}"))?;
            let message = format!("keccak: add {hash_hex}");
            let mut args = vec!["commit-tree", root.as_str()];
            if let Some(base) = &base {
                args.extend(["-p", base.as_str()]);
            }
            args.extend(["-m", message.as_str()]);
            git(&args, None)?
        }
    };
    git(
        &["update-ref", &format!("refs/heads/{branch}"), &commit],
        None,
    )?;
    git(&["push", remote, &refspec], None)?;
    let mut result = result;
    result["commit"] = json!(commit);
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::{parse_github_remote, raw_url};

    #[test]
    fn derives_the_raw_url_from_ssh_and_https_remotes() {
        for remote in [
            "git@github.com:acme/widgets.git",
            "https://github.com/acme/widgets",
            "https://github.com/acme/widgets.git/",
        ] {
            let (owner, repo) = parse_github_remote(remote).unwrap();
            assert_eq!(
                raw_url(&owner, &repo, "keccak", "aabb"),
                "https://raw.githubusercontent.com/acme/widgets/keccak/aa/bb",
                "{remote}"
            );
        }
        assert!(parse_github_remote("https://gitlab.com/acme/widgets").is_none());
    }
}
