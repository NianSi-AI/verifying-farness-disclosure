"""Run from lean/. Inspect project sources and freshly imported theorem dependencies."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess
import sys

NAMES = ("Joint.Stage.deterministic_boundary", "Joint.Stage.deterministic_upper")
EXPECTED = {"propext", "Classical.choice", "Quot.sound"}
WORD = re.compile(r"[\w'!?₀-₉]+")
RAW = re.compile(r'r(#*)"')


def tokens(text):
    i = depth = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            i = text.find("\n", i)
            if i < 0:
                break
        elif text[i] == "«":
            i = text.index("»", i + 1) + 1
        elif raw := RAW.match(text, i):
            end = '"' + raw[1]
            i = text.index(end, raw.end()) + len(end)
        elif text[i] == '"':
            i += 1
            while i < len(text) and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            if i >= len(text):
                raise ValueError("unterminated string")
            i += 1
        elif text[i] == "'" and (char := re.match(r"'(?:\\.|[^\\'])'", text[i:])):
            i += char.end()
        elif word := WORD.match(text, i):
            yield word[0], i
            i = word.end()
        else:
            i += 1
    if depth:
        raise ValueError("unterminated block comment")


def sources():
    files = sorted(p for p in Path(".").rglob("*.lean")
                   if p.parts[0] not in {".lake", ".git"})
    if Path("Joint.lean") not in files:
        raise SystemExit("Run from lean/ with Joint.lean present")
    for path in files:
        text = path.read_text(encoding="utf-8")
        for token, pos in tokens(text):
            if token in {"sorry", "admit", "axiom", "sorryAx"}:
                raise SystemExit(f"{path}:{1 + text.count(chr(10), 0, pos)}: {token}")
    print(f"Checked {len(files)} project Lean files")


def verify(output):
    lines = output.strip().splitlines()
    if len(lines) != len(NAMES):
        raise SystemExit("Missing, duplicated or unexpected axiom output")
    for name, line in zip(NAMES, lines):
        match = re.fullmatch(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]+)\]", line)
        if not match:
            raise SystemExit(f"Cannot parse dependencies of {name}")
        names = [s.strip() for s in match[1].split(",")]
        if len(names) != len(EXPECTED) or set(names) != EXPECTED:
            raise SystemExit(f"Unexpected dependencies of {name}: {names}")


def axioms():
    with TemporaryDirectory() as folder:
        probe = Path(folder) / "Check.lean"
        probe.write_text("import Joint\n" + "".join(f"#print axioms {n}\n" for n in NAMES),
                         encoding="utf-8")
        out = subprocess.check_output(["lake", "env", "lean", str(probe)], text=True)
        print(out, end="")
        verify(out)


if __name__ == "__main__":
    if sys.argv[1:] == ["sources"]:
        sources()
    elif sys.argv[1:] == ["axioms"]:
        axioms()
    else:
        raise SystemExit("Expected sources or axioms")
