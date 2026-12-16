use std::collections::{BTreeMap, BTreeSet};

use bamts_compiler::source::{SourceText, TextRange, Utf16Pos};

use super::invalid;
use crate::{
    Result,
    catalog::{LINE_TERMINATORS, parse_directive_line},
    suite::is_safe_logical_path,
};

pub(super) struct Document {
    pub path: String,
    pub text: SourceText,
}

#[derive(Clone, Copy)]
pub(super) struct Position {
    pub file: usize,
    pub offset: Utf16Pos,
}

#[derive(Default)]
pub(super) struct Fixture {
    pub files: Vec<Document>,
    pub markers: BTreeMap<String, Position>,
    pub ranges: Vec<(usize, TextRange)>,
}

fn marker_prefix(input: &str) -> Option<(&str, &str)> {
    let body = input.strip_prefix("/*")?;
    let end = body.find(|ch: char| !ch.is_ascii_alphanumeric() && !matches!(ch, '_' | '$'))?;
    Some((&body[..end], body[end..].strip_prefix("*/")?))
}

fn directive_text(line: &str) -> &str {
    line.trim_matches(|c: char| c == '\u{feff}' || c.is_whitespace())
}

fn preamble(file: &bamts_compiler::syntax::SourceFile) -> Result<&str> {
    let source = file.source_text();
    let start = file
        .statements()
        .first()
        .ok_or_else(|| invalid("missing assertion"))?
        .range()
        .start();
    let first = source.utf16_to_byte(start).map_err(invalid)?;
    let (preamble, script) = source.as_str().split_at(first);
    for line in script.split(LINE_TERMINATORS) {
        let line = directive_text(line);
        if line.starts_with("////") || parse_directive_line(line).is_some() {
            return Err(invalid("virtual input after script start"));
        }
    }
    Ok(preamble)
}

impl Fixture {
    pub fn parse(file: &bamts_compiler::syntax::SourceFile, basename: &str) -> Result<Self> {
        let preamble = preamble(file)?;
        let mut fixture = Self::default();
        let mut filename = None;
        let mut lines = Vec::new();
        for line in preamble.split(LINE_TERMINATORS) {
            let directive = directive_text(line);
            if directive.starts_with("////") && !line.starts_with("////") {
                return Err(invalid("indented virtual input"));
            }
            if let Some(body) = line.strip_prefix("////") {
                lines.push(body);
            } else if let Some(directive) = parse_directive_line(directive) {
                let (name, path) = directive?;
                if name != "filename" {
                    return Err(invalid(format!("unsupported directive @{name}")));
                }
                if filename.is_some() || !lines.is_empty() {
                    fixture.document(filename.take().as_deref().unwrap_or(basename), &lines)?;
                    lines.clear();
                }
                filename = Some(path);
            }
        }
        fixture.document(filename.as_deref().unwrap_or(basename), &lines)?;
        let mut paths: BTreeSet<&str> = BTreeSet::new();
        if let Some(duplicate) = fixture
            .files
            .iter()
            .find(|file| !paths.insert(file.path.as_str()))
        {
            return Err(invalid(format!(
                "duplicate virtual file `{}`",
                duplicate.path
            )));
        }
        Ok(fixture)
    }

    fn document(&mut self, path: &str, lines: &[&str]) -> Result<()> {
        if lines.is_empty() {
            return Err(invalid(format!("missing //// input for `{path}`")));
        }
        let path = path.strip_prefix('/').unwrap_or(path);
        if !is_safe_logical_path(path)
            || path.contains(['\\', ':', '\0'])
            || path.split('/').any(|s| s.ends_with(['.', ' ']))
        {
            return Err(invalid(format!("invalid virtual path `{path}`")));
        }
        let dedent = lines
            .iter()
            .all(|line| line.is_empty() || line.starts_with(' '));
        let mut marked = String::new();
        for (i, line) in lines.iter().enumerate() {
            if i != 0 {
                marked.push('\n');
            }
            marked.push_str(if dedent {
                line.strip_prefix(' ').unwrap_or(line)
            } else {
                line
            });
        }
        let text = self.unmark(&marked)?;
        self.files.push(Document {
            path: path.to_owned(),
            text,
        });
        Ok(())
    }

    fn unmark(&mut self, mut input: &str) -> Result<SourceText> {
        let mut text = String::with_capacity(input.len());
        let mut markers = Vec::new();
        let mut opened = Vec::new();
        let mut ranges = Vec::new();
        while let Some(next) = input.find(['/', '[', '|', '{', '\\']) {
            text.push_str(&input[..next]);
            input = &input[next..];
            if let Some((name, rest)) = marker_prefix(input) {
                markers.push((name, text.len()));
                input = rest;
            } else if let Some(rest) = input.strip_prefix("[|") {
                opened.push(ranges.len());
                ranges.push((text.len(), 0));
                input = rest;
            } else if let Some(rest) = input.strip_prefix("|]") {
                let index = opened.pop().ok_or_else(|| invalid("unmatched range end"))?;
                ranges[index].1 = text.len();
                input = rest;
            } else if ["{|", "|}", "\\[|", "\\|]", "\\/*"]
                .iter()
                .any(|prefix| input.starts_with(prefix))
            {
                return Err(invalid("unsupported object marker or escaped markup"));
            } else {
                text.push_str(&input[..1]);
                input = &input[1..];
            }
        }
        if !opened.is_empty() {
            return Err(invalid("unterminated range"));
        }
        text.push_str(input);
        let text = SourceText::new(text).map_err(|e| invalid(e.to_string()))?;
        let position = |byte| text.byte_to_utf16(byte).map_err(|e| invalid(e.to_string()));
        let file = self.files.len();
        for (name, byte) in markers {
            let point = Position {
                file,
                offset: position(byte)?,
            };
            if self.markers.insert(name.to_owned(), point).is_some() {
                return Err(invalid(format!("duplicate marker `{name}`")));
            }
        }
        for (start, end) in ranges {
            let span = TextRange::new(position(start)?, position(end)?)
                .map_err(|e| invalid(e.to_string()))?;
            self.ranges.push((file, span));
        }
        Ok(text)
    }

    pub fn marker(&self, name: &str) -> Result<Position> {
        self.markers
            .get(name)
            .copied()
            .ok_or_else(|| invalid(format!("unknown marker `{name}`")))
    }
}
