//! TLC's command line: `tla-rs Spec.tla [-config Spec.cfg] [-workers N] ...`, with TLC's
//! single-dash options.

use std::path::PathBuf;

use clap::Parser;
use tla_tools_checker::graph::Dump;

/// Checks a TLA+ spec as TLC does: `java tlc2.TLC Spec.tla`.
#[derive(Debug, Parser)]
#[command(name = "tla-rs", version)]
pub struct Args {
    /// The spec: `Spec.tla`, `Spec`, or its configuration `Spec.cfg`.
    pub spec: PathBuf,
    /// The model configuration. Defaults to the spec's with `.cfg` for `.tla`.
    #[arg(long, value_name = "FILE")]
    pub config: Option<PathBuf>,
    /// The number of workers, or `auto` for one per core.
    #[arg(long, value_name = "COUNT", default_value = "1")]
    pub workers: Workers,
    /// Don't check for deadlock.
    #[arg(long)]
    pub deadlock: bool,
    /// The seed of TLC's random choices.
    #[arg(long, default_value_t = 0, allow_negative_numbers = true)]
    pub seed: i64,
    /// TLC's index of the fingerprint polynomial. tla-rs fingerprints as TLC does with 0.
    #[arg(long, value_name = "NUM")]
    pub fp: Option<i64>,
    /// Don't print warnings.
    #[arg(long)]
    pub nowarning: bool,
    /// Frame each message with TLC's code and level, for a program that reads the output.
    #[arg(long)]
    pub tool: bool,
    /// When to check the temporal properties. tla-rs checks them once the search is done, as
    /// TLC does with `final`.
    #[arg(long, value_name = "final|default|seqfinal|off")]
    pub lncheck: Option<String>,
    /// The directory of TLC's states (ignored: tla-rs keeps them in memory).
    #[arg(long, value_name = "DIR")]
    pub metadir: Option<PathBuf>,
    /// Don't generate the trace exploration spec (tla-rs generates none).
    #[arg(long = "noGenerateSpecTE")]
    pub no_generate_spec_te: bool,
    /// Clean up TLC's state directory after checking (ignored: tla-rs writes none).
    #[arg(long)]
    pub cleanup: bool,
    /// A directory of modules the spec uses, as TLC's `-DTLA-Library`. May be repeated.
    #[arg(long, value_name = "DIR")]
    pub library: Vec<PathBuf>,
    /// TLC's `-dump [dot[,colorize][,actionlabels][,snapshot]] FILE`: write each state found
    /// to `FILE.dump`, or the state graph to `FILE.dot`.
    #[arg(long, value_name = "FILE")]
    pub dump: Option<PathBuf>,
    /// The format `-dump` names before its file, such as `dot,actionlabels`.
    #[arg(long, hide = true)]
    pub dump_format: Option<String>,
}

/// How many workers `-workers` asks for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Workers {
    Count(usize),
    Auto,
}

impl Workers {
    /// How many workers search: one per core for `auto`.
    pub fn count(self) -> usize {
        match self {
            Workers::Count(count) => count,
            Workers::Auto => std::thread::available_parallelism().map_or(1, |count| count.get()),
        }
    }
}

impl std::str::FromStr for Workers {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, String> {
        match text {
            "auto" => Ok(Workers::Auto),
            _ => match text.parse::<usize>() {
                Ok(count) if count > 0 => Ok(Workers::Count(count)),
                _ => Err(format!("expected a positive number of workers or auto, not {text}")),
            },
        }
    }
}

/// The options that take TLC's single dash.
const LONG_OPTIONS: &[&str] = &[
    "config",
    "workers",
    "deadlock",
    "seed",
    "fp",
    "nowarning",
    "tool",
    "lncheck",
    "metadir",
    "noGenerateSpecTE",
    "cleanup",
    "library",
    "help",
    "version",
];

const LIBRARY_PROPERTY: &str = "-DTLA-Library=";

/// TLC's `-dump`, whose file may follow a format starting with `dot`.
const DUMP: &str = "-dump";

/// The arguments with TLC's `-option` spelled `--option`, and Java's `-DTLA-Library=a:b` as
/// `--library` options.
pub fn normalize(args: impl IntoIterator<Item = String>) -> Vec<String> {
    let mut normalized = Vec::new();
    let mut args = args.into_iter().peekable();
    while let Some(arg) = args.next() {
        // TLC reads a format before the file when the argument after `-dump` starts with `dot`
        // and another follows it.
        if arg == DUMP {
            let format = args.next_if(|format| format.starts_with("dot"));
            match (format, args.peek()) {
                (Some(format), Some(_)) => {
                    normalized.extend(["--dump-format".to_owned(), format]);
                    normalized.push("--dump".into());
                }
                (Some(file), None) => normalized.extend(["--dump".to_owned(), file]),
                (None, _) => normalized.push("--dump".into()),
            }
            if let Some(file) = args.next() {
                normalized.push(file);
            }
            continue;
        }
        if let Some(directories) = arg.strip_prefix(LIBRARY_PROPERTY) {
            for directory in std::env::split_paths(directories) {
                normalized.push("--library".into());
                normalized.push(directory.to_string_lossy().into_owned());
            }
            continue;
        }
        let name = arg.strip_prefix('-').filter(|rest| !rest.starts_with('-'));
        let name = name.map(|rest| rest.split_once('=').map_or(rest, |(name, _)| name));
        match name {
            Some(name) if LONG_OPTIONS.contains(&name) => normalized.push(format!("-{arg}")),
            _ => normalized.push(arg),
        }
    }
    normalized
}

impl Args {
    /// The arguments of the process, with TLC's spelling.
    pub fn parse_tlc(args: impl IntoIterator<Item = String>) -> Result<Self, clap::Error> {
        Args::try_parse_from(normalize(args))
    }

    /// The spec's `.tla` file: `Spec` and `Spec.cfg` name `Spec.tla`.
    pub fn spec_path(&self) -> PathBuf {
        match self.spec.extension().and_then(|extension| extension.to_str()) {
            Some("tla") => self.spec.clone(),
            Some("cfg") => self.spec.with_extension("tla"),
            _ => {
                let mut path = self.spec.clone().into_os_string();
                path.push(".tla");
                PathBuf::from(path)
            }
        }
    }

    /// What `-dump` asks for: the file, with TLC's extension added unless it has it, and the
    /// format, whose parts TLC looks for anywhere in it.
    pub fn dump(&self) -> Option<Dump> {
        let path = self.dump.as_ref()?;
        let format = self.dump_format.as_deref().map(str::to_lowercase);
        let dot = format.is_some();
        let has = |part: &str| format.as_deref().is_some_and(|format| format.contains(part));
        let extension = if dot { ".dot" } else { ".dump" };
        let mut file = path.clone().into_os_string();
        if !file.to_string_lossy().ends_with(extension) {
            file.push(extension);
        }
        Some(Dump {
            path: PathBuf::from(file),
            dot,
            colorize: has("colorize"),
            action_labels: has("actionlabels"),
            snapshot: has("snapshot"),
        })
    }

    /// The configuration: the one `-config` names, or the spec's with `.cfg` for `.tla`.
    pub fn config_path(&self) -> PathBuf {
        self.config.clone().unwrap_or_else(|| self.spec_path().with_extension("cfg"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(args: &[&str]) -> Args {
        let args = std::iter::once("tla-rs").chain(args.iter().copied()).map(String::from);
        Args::parse_tlc(args).unwrap()
    }

    #[test]
    fn reads_tlc_single_dash_options() {
        let args = parse(&[
            "-config",
            "Other.cfg",
            "-workers",
            "auto",
            "-deadlock",
            "-seed",
            "-4",
            "-fp",
            "0",
            "-nowarning",
            "-lncheck",
            "final",
            "-metadir",
            "states",
            "-cleanup",
            "-noGenerateSpecTE",
            "Spec.tla",
        ]);
        assert_eq!(args.config, Some(PathBuf::from("Other.cfg")));
        assert_eq!(args.workers, Workers::Auto);
        assert!(args.deadlock && args.nowarning && args.cleanup && args.no_generate_spec_te);
        assert_eq!(args.seed, -4);
        assert_eq!(args.fp, Some(0));
        assert_eq!(args.lncheck.as_deref(), Some("final"));
        assert_eq!(args.spec_path(), PathBuf::from("Spec.tla"));
        assert_eq!(args.config_path(), PathBuf::from("Other.cfg"));
    }

    #[test]
    fn defaults_the_configuration_to_the_spec_s() {
        let args = parse(&["dir/Spec"]);
        assert_eq!(args.spec_path(), PathBuf::from("dir/Spec.tla"));
        assert_eq!(args.config_path(), PathBuf::from("dir/Spec.cfg"));
        assert_eq!(parse(&["Spec.cfg"]).spec_path(), PathBuf::from("Spec.tla"));
        assert_eq!(parse(&["Spec.tla"]).workers, Workers::Count(1));
    }

    #[test]
    fn reads_library_directories() {
        let args = parse(&["-DTLA-Library=a:b", "--library", "c", "-library", "d", "Spec.tla"]);
        let expected: Vec<PathBuf> = ["a", "b", "c", "d"].iter().map(PathBuf::from).collect();
        assert_eq!(args.library, expected);
    }

    #[test]
    fn reads_tlc_s_dump() {
        let args = parse(&["-dump", "dot,actionlabels,colorize", "out/graph", "Spec"]);
        let dump = args.dump().unwrap();
        assert_eq!(dump.path, PathBuf::from("out/graph.dot"));
        assert!(dump.dot && dump.action_labels && dump.colorize && !dump.snapshot);
        assert_eq!(args.spec_path(), PathBuf::from("Spec.tla"));
        let args = parse(&["-dump", "states.dump", "Spec"]);
        let dump = args.dump().unwrap();
        assert_eq!(dump.path, PathBuf::from("states.dump"));
        assert!(!dump.dot);
        // A format with nothing after it is the file.
        let args = parse(&["Spec", "-dump", "dotty"]);
        assert_eq!(args.dump().unwrap().path, PathBuf::from("dotty.dump"));
        assert_eq!(parse(&["Spec.tla"]).dump(), None);
    }

    #[test]
    fn rejects_a_bad_worker_count() {
        let args = ["tla-rs", "-workers", "none", "Spec.tla"].map(String::from);
        assert!(Args::parse_tlc(args).is_err());
    }
}
