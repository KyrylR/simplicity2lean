use std::fmt::Write as _;

pub const REPORT_SCHEMA: &str = "simplicity2lean/report/v1";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Verdict {
    Ok,
    Warn,
    Unknown,
    Critical,
}

impl Verdict {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Ok => "OK",
            Self::Warn => "WARN",
            Self::Unknown => "UNKNOWN",
            Self::Critical => "CRITICAL",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Severity {
    Info,
    Warn,
    Critical,
}

impl Severity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Info => "INFO",
            Self::Warn => "WARN",
            Self::Critical => "CRITICAL",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    pub code: String,
    pub severity: Severity,
    pub span: Option<String>,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QueryReport {
    pub id: String,
    pub name: String,
    pub verdict: Verdict,
    pub complete: bool,
    pub findings: Vec<Finding>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Report {
    pub source: String,
    pub cmr: String,
    pub nodes: usize,
    pub queries: Vec<QueryReport>,
}

impl Report {
    pub fn overall_verdict(&self) -> Verdict {
        self.queries
            .iter()
            .map(|q| q.verdict)
            .max()
            .unwrap_or(Verdict::Ok)
    }

    pub fn to_json(&self) -> String {
        let mut out = String::new();
        out.push_str("{\"schema\":");
        push_json_str(&mut out, REPORT_SCHEMA);
        out.push_str(",\"program\":{\"source\":");
        push_json_str(&mut out, &self.source);
        out.push_str(",\"cmr\":");
        push_json_str(&mut out, &self.cmr);
        let _ = write!(out, ",\"nodes\":{}}},\"verdict\":", self.nodes);
        push_json_str(&mut out, self.overall_verdict().as_str());
        out.push_str(",\"queries\":[");
        for (i, q) in self.queries.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"id\":");
            push_json_str(&mut out, &q.id);
            out.push_str(",\"name\":");
            push_json_str(&mut out, &q.name);
            out.push_str(",\"verdict\":");
            push_json_str(&mut out, q.verdict.as_str());
            let _ = write!(out, ",\"complete\":{},\"findings\":[", q.complete);
            for (j, f) in q.findings.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                out.push_str("{\"code\":");
                push_json_str(&mut out, &f.code);
                out.push_str(",\"severity\":");
                push_json_str(&mut out, f.severity.as_str());
                if let Some(span) = &f.span {
                    out.push_str(",\"span\":");
                    push_json_str(&mut out, span);
                }
                out.push_str(",\"detail\":");
                push_json_str(&mut out, &f.detail);
                out.push('}');
            }
            out.push_str("]}");
        }
        out.push_str("]}");
        out
    }
}

fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verdict_escalates_to_worst_query() {
        let report = Report {
            source: "vault.simf".into(),
            cmr: "00".repeat(32),
            nodes: 60,
            queries: vec![
                QueryReport {
                    id: "Q1".into(),
                    name: "spend_guard_coverage".into(),
                    verdict: Verdict::Warn,
                    complete: true,
                    findings: vec![],
                },
                QueryReport {
                    id: "Q2".into(),
                    name: "reachability_abort".into(),
                    verdict: Verdict::Critical,
                    complete: true,
                    findings: vec![Finding {
                        code: "OPAQUE_BRANCH".into(),
                        severity: Severity::Critical,
                        span: Some("vault.simf:12:5".into()),
                        detail: "live \"hidden\" cmr\n".into(),
                    }],
                },
            ],
        };
        assert_eq!(report.overall_verdict(), Verdict::Critical);
        let json = report.to_json();
        assert!(json.contains("\"schema\":\"simplicity2lean/report/v1\""));
        assert!(json.contains("\"verdict\":\"CRITICAL\""));
        assert!(json.contains("live \\\"hidden\\\" cmr\\n"));
    }
}
