"""Check links and theorem coverage with the Python standard library."""
from pathlib import Path
import json
import re

readme = Path("README.md").read_text()
# GitHub's README renderer rejects this macro even when ordinary TeX accepts it.
if re.search(r"\\operatorname\b", readme):
    raise SystemExit("README.md uses an unsupported GitHub math command: operatorname")
metadata = Path("formalization.yaml").read_text()
citation = Path("CITATION.cff").read_text()
for target in re.findall(r"\]\(([^)]+)\)", readme):
    if target.startswith("https://"):
        if "/actions/workflows/" in target:
            assert Path(".github/workflows", target.split("/workflows/")[1].split("/")[0]).is_file()
    else:
        assert Path(target.split("#")[0]).exists(), target
assert "Apache-2.0" in citation and "Apache-2.0" in metadata
assert Path("papers/uniform.pdf").read_bytes().startswith(b"%PDF")
assert Path("papers/uniform.tex").is_file()
assert "sorry_count: 0" in metadata
names = set()
for path in Path("Audit").glob("*/comparator.json"):
    config = json.loads(path.read_text())
    for name in config["theorem_names"]:
        theorem = name.split(".")[-1]
        assert "declaration: LatticeFPP." + theorem + "\n" in metadata, theorem
        assert "LatticeFPP." + theorem in (path.parent / "Solution.lean").read_text()
        names.add(theorem)
    assert str(path) in metadata
    assert str(path.parent / "Challenge.lean") in readme
for name, filename in re.findall(r"declaration: LatticeFPP\.(\w+)\s+file: (\S+)", metadata):
    assert "theorem " + name + " " in Path(filename).read_text()
    assert filename in readme
    names.remove(name)
assert not names
print("Metadata, theorem coverage and local links passed.")
