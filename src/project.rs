use std::fs::{self, File};
use std::io::{self, Write};
use std::path::Path;

use super::{validate_module, Result};

fn has_lakefile(dir: &Path) -> bool {
    dir.join("lakefile.toml").exists() || dir.join("lakefile.lean").exists()
}

// Review must never run Lake to discover an author's project.
pub(crate) fn root() -> &'static Path {
    if has_lakefile(Path::new(".")) {
        Path::new(".")
    } else {
        Path::new("lean")
    }
}

// Keep suggested commands copyable when an author chooses a path with spaces.
pub(crate) fn shell_path(path: &Path) -> String {
    let path = path.to_string_lossy();
    if path
        .bytes()
        .all(|c| c.is_ascii_alphanumeric() || b"._/-".contains(&c))
    {
        path.into_owned()
    } else {
        format!("'{}'", path.replace('\'', "'\\''"))
    }
}

fn create(path: &Path, contents: &str) -> Result<()> {
    match File::create_new(path) {
        Ok(mut file) => {
            file.write_all(contents.as_bytes())?;
            println!("Created {}", path.display());
        }
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists && path.is_file() => {
            println!("Kept {}", path.display());
        }
        Err(e) => return Err(format!("cannot create {}: {e}", path.display()).into()),
    }
    Ok(())
}

fn lakefile(library: &str) -> String {
    let version = env!("CARGO_PKG_VERSION");
    format!(
        r#"name = "contracts"
defaultTargets = ["{library}"]

[[require]]
name = "simplicity2lean"
git = "https://github.com/KyrylR/simplicity2lean"
rev = "v{version}"
subDir = "lean"

[[lean_lib]]
name = "{library}"
globs = ["{library}.+"]
"#
    )
}

pub(crate) fn init(module: &str, dir: &Path) -> Result<()> {
    validate_module(module)?;
    let library = module.split('.').next().unwrap();
    let contract = dir.join(module.replace('.', "/"));
    let proofs = contract.join("Proofs");

    fs::create_dir_all(&proofs)?;
    if has_lakefile(dir) {
        println!("Kept the existing Lake configuration.");
        println!("Check that it requires simplicity2lean and declares {library}.");
    } else {
        create(&dir.join("lakefile.toml"), &lakefile(library))?;
    }
    create(
        &dir.join("lean-toolchain"),
        include_str!("../lean/lean-toolchain"),
    )?;
    println!("Optional proof helpers go in {}", proofs.display());
    println!("Next, replace PROGRAM with your program file and run");
    println!(
        "  simplicity2lean extract PROGRAM --module {module} --out-dir {}",
        shell_path(&contract)
    );
    println!(
        "Write {module}.Policy and {module}.Spec before running prove. No proof has been checked."
    );
    Ok(())
}
