use std::{
    fmt::Write as _,
    io::Write as _,
    process::{Command, Stdio},
};

use json::{Value, json};

use crate::{
    error::{Error, Kind, Result},
    hex, insert,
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
    let name = args.first().copied().unwrap_or_default();
    let mut child = command
        .spawn()
        .map_err(|e| failed(format!("run git: {e}")))?;
    if let (Some(input), Some(mut stdin)) = (input, child.stdin.take()) {
        stdin
            .write_all(input)
            .map_err(|e| failed(format!("git {name}: {e}")))?;
    }
    let output = child
        .wait_with_output()
        .map_err(|e| failed(format!("git {name}: {e}")))?;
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

pub(crate) fn parse_github_remote(url: &str) -> Option<(String, String)> {
    let rest = if let Some(rest) = url.strip_prefix("git@github.com:") {
        rest
    } else {
        let rest = url.strip_prefix("https://github.com/")?;
        rest.strip_suffix('/').unwrap_or(rest)
    };
    let (owner, repo) = rest.split_once('/')?;
    let repo = repo
        .strip_suffix(".git")
        .filter(|r| !r.is_empty())
        .unwrap_or(repo);
    (!owner.is_empty() && !repo.is_empty()).then(|| (owner.to_owned(), repo.to_owned()))
}

pub(crate) fn raw_url(owner: &str, repo: &str, branch: &str, hash_hex: &str) -> String {
    format!(
        "https://raw.githubusercontent.com/{owner}/{repo}/{branch}/{}/{}",
        &hash_hex[..2],
        &hash_hex[2..]
    )
}

fn entries(tree: &str) -> Result<Vec<(String, String)>> {
    Ok(git(&["ls-tree", tree], None)?
        .lines()
        .filter_map(|line| line.split_once('\t'))
        .map(|(meta, name)| (name.to_owned(), meta.to_owned()))
        .collect())
}

fn commit_blob(base: Option<&str>, hash_hex: &str, blob: &str) -> Result<String> {
    let (dir, file) = hash_hex.split_at(2);
    let inner = match base {
        Some(base) if try_git(&["rev-parse", "--verify", &format!("{base}:{dir}")]).is_some() => {
            entries(&format!("{base}:{dir}"))?
        }
        _ => Vec::new(),
    };
    let inner = mktree(inner, file, format!("100644 blob {blob}"))?;
    let root = match base {
        Some(base) => entries(base)?,
        None => Vec::new(),
    };
    let root = mktree(root, dir, format!("040000 tree {inner}"))?;
    let message = format!("keccak: add {hash_hex}");
    let mut args = vec!["commit-tree", root.as_str()];
    if let Some(base) = base {
        args.extend(["-p", base]);
    }
    args.extend(["-m", message.as_str()]);
    git(&args, None)
}

fn mktree(mut entries: Vec<(String, String)>, name: &str, meta: String) -> Result<String> {
    entries.retain(|(entry, _)| entry != name);
    entries.push((name.to_owned(), meta));
    entries.sort();
    let mut listing = String::new();
    for (name, meta) in &entries {
        let _ = writeln!(listing, "{meta}\t{name}");
    }
    git(&["mktree"], Some(listing.as_bytes()))
}

pub(crate) fn upload(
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
        insert(
            &mut result,
            "planned",
            json!({ "push": format!("git push {remote} {refspec}") }),
        );
        return Ok(result);
    }

    let commit = if let (Some(base), true) = (&base, present) {
        base.clone()
    } else {
        commit_blob(base.as_deref(), &hash_hex, &blob)?
    };
    git(
        &["update-ref", &format!("refs/heads/{branch}"), &commit],
        None,
    )?;
    git(&["push", remote, &refspec], None)?;
    let mut result = result;
    insert(&mut result, "commit", json!(commit));
    Ok(result)
}
