"""Audit the transitive axiom reports of OddDilationTests."""
import re
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O to enable checks.")

base = Path(__file__).resolve().parents[2]
text = Path(sys.argv[1]).read_text()
tests = (base / "OddDilationTests.lean").read_text()
assert not re.search(r": (?:error|warning)(?:\(.*?\))?:", text)
expected = ["E612.Odd."+s for s in re.findall(r"^#print axioms (\S+)", tests, re.M)]
names = set()
allowed = {"propext", "Quot.sound", "Classical.choice"}
for name, _, words in re.findall(
        r"'(E612\.Odd\.[^']+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", text):
    used = set(words.replace(",", " ").split())
    assert used <= allowed, (name, used)
    names.add(name)
assert names == set(expected) and len(expected) == len(names), set(expected) ^ names
print(len(names), "transitive axiom reports checked.")
print(len(re.findall(r"^example ", tests, re.M)), "kernel examples checked.")
