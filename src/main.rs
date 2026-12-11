use std::env;
use std::process::ExitCode;

const USAGE: &str = "\
Usage: simplicity2lean <command> [args...]

Commands:
  check    Run static analysis (Q1-Q7) and consensus smoke checks
  extract  Extract Lean 4 skeleton, CMR certificates, and liveness stubs
  verify   Check drift, static gates, Lean proofs, and axiom hygiene
  --help   Print this help message
";

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    match args.next().as_deref() {
        None | Some("-h" | "--help") => {
            print!("{USAGE}");
            ExitCode::SUCCESS
        }
        Some("-V" | "--version") => {
            println!("simplicity2lean {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        Some(cmd @ ("check" | "extract" | "verify")) => {
            eprintln!(
                "simplicity2lean {cmd}: not yet wired (waiting on rust4simplicity spec/jet completion)"
            );
            ExitCode::from(2)
        }
        Some(other) => {
            eprintln!("error: unknown command '{other}'\n\n{USAGE}");
            ExitCode::from(2)
        }
    }
}
