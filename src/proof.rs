use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::{project, read_program, validate_module, Result};

const TOOLCHAIN: &str = include_str!("../proof/lean-toolchain");

// Use the same single git pin as the author build. Fail closed on a manifest format change.
fn spec_revision() -> Result<&'static str> {
    let mut pins = include_str!("../lean/lake-manifest.json")
        .lines()
        .filter_map(|line| line.trim().strip_prefix("\"rev\": \""));
    let rev = pins
        .next()
        .and_then(|s| s.strip_suffix("\","))
        .filter(|r| r.len() == 40 && r.bytes().all(|c| c.is_ascii_hexdigit()));
    match (rev, pins.next()) {
        (Some(pin), None) => Ok(pin),
        _ => Err("expected exactly one pinned simplicity-spec revision".into()),
    }
}

#[derive(Default)]
struct Inputs {
    program: Option<PathBuf>,
    pin: Option<String>,
    policy: Option<PathBuf>,
    proof: Option<PathBuf>,
}

impl Inputs {
    fn parse(args: &[OsString]) -> Result<Self> {
        let mut inputs = Self::default();
        let mut rest = args;
        while let [flag, value, tail @ ..] = rest {
            if value.is_empty() || value.as_encoded_bytes().starts_with(b"--") {
                return Err(format!("missing value for {}", flag.to_string_lossy()).into());
            }

            match flag.to_str() {
                Some("--program") if inputs.program.is_none() => {
                    inputs.program = Some(value.into())
                }
                Some("--policy") if inputs.policy.is_none() => inputs.policy = Some(value.into()),
                Some("--proof") if inputs.proof.is_none() => inputs.proof = Some(value.into()),
                Some("--cmr") if inputs.pin.is_none() => {
                    let hex = value.to_string_lossy();
                    if hex.len() != 64 || !hex.bytes().all(|c| c.is_ascii_hexdigit()) {
                        return Err("--cmr needs exactly 64 hexadecimal digits".into());
                    }
                    inputs.pin = Some(hex.to_ascii_lowercase());
                }
                _ => {
                    return Err(
                        format!("unknown or repeated option {}", flag.to_string_lossy()).into(),
                    )
                }
            }
            rest = tail;
        }
        if let [flag] = rest {
            return Err(format!("missing value for {}", flag.to_string_lossy()).into());
        }
        Ok(inputs)
    }

    fn commitment(&self, dir: &Path) -> Result<(String, &'static str)> {
        if let (None, Some(pin)) = (&self.program, &self.pin) {
            return Ok((pin.clone(), "explicit pin"));
        }

        let default = dir.join("Program.base64");
        let path = self.program.as_deref().unwrap_or(&default);
        let root = read_program(path)?.root.cmr().to_string();
        if let Some(pin) = &self.pin {
            if *pin != root {
                return Err(
                    format!("CMR mismatch: expected {pin}, program commits to {root}").into(),
                );
            }
            return Ok((root, "rust4simplicity + explicit pin"));
        }
        Ok((root, "rust4simplicity from program, no external pin"))
    }
}

pub(super) fn prove(module: &str, args: &[OsString]) -> Result<()> {
    validate_module(module)?;
    let out = match args {
        [] => PathBuf::from(module.rsplit('.').next().unwrap()).with_extension("ndjson"),
        [flag, path] if flag == "--out" => PathBuf::from(path),
        _ => return Err("usage: simplicity2lean prove <module> [--out <file.ndjson>]".into()),
    };
    if out.extension() != Some("ndjson".as_ref())
        || out.is_dir()
        || out.as_os_str().as_encoded_bytes().starts_with(b"--")
    {
        return Err("expected an output filename ending in .ndjson".into());
    }

    let project = project::root();
    let dir = project.join(module.replace('.', "/"));
    for file in ["Spec.lean", "Policy.lean", "Skel.lean", "Live.lean"] {
        let path = dir.join(file);
        if !path.is_file() {
            return Err(format!("missing author file {}", path.display()).into());
        }
    }
    let root = read_program(&dir.join("Program.base64"))?.root.cmr();
    eprintln!("Exporting {module} for {root} using {}", TOOLCHAIN.trim());
    let status = driver(include_str!("prove.sh"), module, &root.to_string())
        .arg(std::env::current_dir()?.join(&out))
        .arg(project)
        .status()?;
    if !status.success() {
        return Err(
            format!("export failed for {module}.Spec (certified and live required)").into(),
        );
    }

    println!("Exported {}", out.display());
    println!(
        "Review with simplicity2lean verify {module} --proof {}",
        project::shell_path(&out)
    );
    Ok(())
}

fn driver(script: &str, module: &str, root: &str) -> Command {
    let mut cmd = Command::new("bash");
    cmd.args(["-c", script, "simplicity2lean", module, root])
        .env_remove("BASH_ENV")
        .env_remove("ENV")
        .env("S2L_TOOLCHAIN", TOOLCHAIN.trim())
        .env(
            "S2L_ROOTS",
            include_str!("../proof/roots").replace('\n', " "),
        );
    cmd
}

pub(super) fn verify(module: &str, args: &[OsString]) -> Result<()> {
    validate_module(module)?;
    let dir = project::root().join(module.replace('.', "/"));
    let inputs = Inputs::parse(args)?;
    let proof = inputs.proof.as_ref().ok_or("missing --proof <file>")?;
    let policy = inputs
        .policy
        .clone()
        .unwrap_or_else(|| dir.join("Policy.lean"));
    let (root, source) = inputs.commitment(&dir)?;
    for (kind, file) in [("policy", &policy), ("proof", proof)] {
        if !file.is_file() {
            return Err(format!("missing {kind} file {}", file.display()).into());
        }
    }

    let rev = spec_revision()?;
    eprintln!("Checking {module}.Policy against {root} ({source})");
    let status = driver(include_str!("verify.sh"), module, &root)
        .arg(policy.canonicalize()?)
        .arg(proof.canonicalize()?)
        .env("S2L_REV", rev)
        .env("S2L_CHECK", include_str!("../proof/Check.lean"))
        .env(
            "S2L_STATEMENT",
            include_str!("../lean/Simplicity2Lean/Statement.lean"),
        )
        .status()?;
    if !status.success() {
        return Err(
            "verification failed. Check the program, reviewed policy and proof export".into(),
        );
    }
    println!("verified: {module}.Policy ({})", policy.display());
    println!("cmr: {root} ({source})");
    println!("spec: rust4simplicity {rev}");
    println!(
        "replay: leanchecker ({}) + Nanoda (propext, Quot.sound)",
        TOOLCHAIN.trim()
    );
    println!(
        "guarantee: policy or commitment collision for every successful well-formed execution"
    );
    println!("liveness: one agreeing execution satisfies the policy in the Elements model");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(args: &[&str]) -> Result<Inputs> {
        Inputs::parse(&args.iter().map(OsString::from).collect::<Vec<_>>())
    }

    #[test]
    fn embedded_spec_pin() -> Result<()> {
        let pin = spec_revision()?;
        let manifest = include_str!("../lean/lake-manifest.json");
        assert!(manifest.contains(&format!("\"inputRev\": \"{pin}\"")));
        assert!(manifest.contains("https://github.com/KyrylR/rust4simplicity"));
        Ok(())
    }

    #[test]
    fn rejects_ambiguous_inputs() {
        for args in [
            &["--proof", ""][..],
            &["--proof", "a", "--proof", "b"],
            &["--policy", "--proof"],
            &["--program"],
            &["--cmr", "deadbeef"],
            &["--unknown", "a"],
        ] {
            assert!(parse(args).is_err(), "{args:?}");
        }
        assert!(parse(&["--cmr", &"x".repeat(64)]).is_err());
    }

    #[test]
    fn explicit_pin_needs_no_program() -> Result<()> {
        let inputs = parse(&["--cmr", &"AD".repeat(32)])?;
        assert_eq!(
            inputs.commitment(Path::new("without-a-program"))?,
            ("ad".repeat(32), "explicit pin")
        );
        Ok(())
    }

    #[test]
    fn reject_invalid_prove_requests_before_author_build() {
        for module in ["..", "X/Y", "Init.Foo", "Demo\nimport Lean"] {
            assert!(prove(module, &[]).is_err());
        }
        for args in [
            vec!["--out"],
            vec!["--out", "Policy.lean"],
            vec!["--cmr", "deadbeef"],
        ] {
            let flags = args.into_iter().map(OsString::from).collect::<Vec<_>>();
            assert!(prove("Contracts.Option", &flags)
                .unwrap_err()
                .to_string()
                .contains("ndjson"));
        }
    }
}
