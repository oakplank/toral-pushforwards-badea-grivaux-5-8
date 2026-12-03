"""Compile each local module in a new directory and replay it with Lean's checker.

Run with "lake env python verify.py" after fetching the pinned mathlib cache.
Python 3.10 or later. The compiled Lean and mathlib dependencies are trusted.
"""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECLARATIONS = {
    "ToralKernel": ["finite_orbit_sum_bijective"],
    "ToralDeterminant": [
        "matrix_geometric_det_unit", "integer_det_coprime", "toral_denominator_progression"
    ],
    "ToralRounding": ["integer_basis_round"],
    "NeutralVisits": [
        "separated_circle_visits", "stationary_shear_bound", "stationary_nilpotent_bound"
    ],
    "BG58Residual": [
        "generic_nonconvergence", "stationary_restrictions", "toral_grid_return",
        "isOpen_small_atoms", "residual_atomless_of_dense_small_atoms",
        "answer_of_local_witness", "answer_of_grid_patches"
    ],
}


def run(args, cwd, env):
    process = subprocess.run(
        args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        text=True, encoding="utf-8", errors="replace"
    )
    print(process.stdout, end="", flush=True)
    process.check_returncode()
    return process.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch-cache", action="store_true",
                        help="Fetch the compiled mathlib imports before verification.")
    args = parser.parse_args()
    if args.fetch_cache:
        imports = set()
        for module in DECLARATIONS:
            source = (ROOT / (module + ".lean")).read_text(encoding="utf-8")
            imports.update(re.findall(r"^import (Mathlib\.[\w.]+)$", source, re.MULTILINE))
        subprocess.run(["lake", "exe", "cache", "get", *sorted(imports)],
                       cwd=ROOT, check=True)
        return
    env = os.environ.copy()
    version = run(["lean", "--version"], ROOT, env)
    if "4.33.1" not in version or LEAN_COMMIT not in version:
        raise RuntimeError("Use the toolchain pinned in lean-toolchain.")
    with tempfile.TemporaryDirectory(prefix="bg58-") as tmp:
        stage = Path(tmp)
        env["LEAN_PATH"] = str(stage) + os.pathsep + env.get("LEAN_PATH", "")
        for module, declarations in DECLARATIONS.items():
            source = stage / (module + ".lean")
            shutil.copyfile(ROOT / source.name, source)
            output = run(
                ["lean", "-j2", "-DwarningAsError=true", f"--root={stage}",
                 "-o", str(stage / (module + ".olean")), str(source)],
                stage, env
            )
            rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
            reported = {name.rsplit(".", 1)[-1] for name, _ in rows}
            if reported != set(declarations):
                raise RuntimeError(f"Printed declarations differ in {module}.")
            for name, names in rows:
                axioms = {axiom.strip() for axiom in names.split(",") if axiom.strip()}
                if axioms - STANDARD_AXIOMS:
                    raise RuntimeError(f"Unexpected axioms in {name}: {axioms}")
            run(["leanchecker", "-v", module], stage, env)
    print("Passed 5 local modules and 15 named declaration audits.")


if __name__ == "__main__":
    main()
