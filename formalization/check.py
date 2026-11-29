"""Check the core and mathlib proofs and audit every public theorem's dependencies."""

import re
import subprocess
import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"'HypothesisS\.(\w+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
)


def main():
    version = subprocess.check_output(["lean", "--version"], cwd=HERE, text=True).strip()
    print(version, flush=True)
    files = sorted(HERE.glob("*.lean")) + sorted((HERE / "analysis").glob("*.lean"))
    if not files:
        raise ValueError("No Lean modules found")
    # Check dependent modules against the current local sources.
    subprocess.check_output(
        ["lake", "build"], cwd=HERE / "analysis", encoding="utf-8", stderr=subprocess.STDOUT,
    )
    count = 0
    for path in files:
        names = set(re.findall(r"^(?:theorem|lemma) (\w+)", path.read_text(encoding="utf-8"), re.M))
        env = [] if path.parent == HERE else ["lake", "env"]
        output = subprocess.check_output(
            [*env, "lean", "-DwarningAsError=true", path.name], cwd=path.parent, encoding="utf-8",
            stderr=subprocess.STDOUT,
        )
        reports = dict(REPORT.findall(output))
        if set(reports) != names:
            raise ValueError(f"{path.name}: axiom reports and public declarations differ: {names ^ reports.keys()}")
        for name, dependencies in reports.items():
            extra = {a.strip() for a in dependencies.split(",") if a.strip()} - ALLOWED
            if extra:
                raise ValueError(f"{path.name}: {name} depends on {extra}")
        count += len(names)
        print(f"{path.name}: {len(names)} public theorems", flush=True)
    print(f"Checked {len(files)} modules and {count} public theorem axiom reports.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.output or str(error))
    except (ValueError, OSError) as error:
        sys.exit(str(error))
