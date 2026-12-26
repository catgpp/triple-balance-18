"""Rebuild the eight Lean files for the ten-object paper in a fresh directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
FILES = ("TenWitness", "TripleCosts", "RankOptimum", "UniformRows",
         "ActualTriples", "DeleteCosts", "Separated", "TenReduction")


def run():
    lean = shutil.which("lean")
    if lean is None:
        raise SystemExit("Install Lean 4.36.0 and put lean on PATH.")
    version = subprocess.check_output([lean, "--version"], cwd=HERE, encoding="utf-8")
    if "version 4.36.0," not in version:
        raise SystemExit("Expected Lean 4.36.0, got " + version)
    print(version.strip(), flush=True)
    with TemporaryDirectory(prefix="triple-lean-") as temp:
        dest = Path(temp)
        env = dict(os.environ, LEAN_PATH=str(dest))
        for mod in FILES:
            src = HERE / (mod + ".lean")
            text = src.read_text(encoding="utf-8")
            if re.search(r"\b(sorry|admit|native_decide|axiom)\b", text):
                raise SystemExit("Review unexpected proof marker in " + mod)
            shutil.copyfile(src, dest / src.name)
        shutil.copyfile(HERE / "lean-toolchain", dest / "lean-toolchain")
        (dest / "Scope.lean").write_text(
            "import TenReduction\n#check Ranking.upper10\n#check Ranking.nine_kind\n"
            "#print Ranking.Exhaustion\n#check Ranking.optimum_if_exhausted\n",
            encoding="ascii")
        for mod in (*FILES, "Scope"):
            proc = subprocess.run([lean, "-j1", "-o", mod + ".olean", mod + ".lean"],
                                  cwd=dest, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf-8")
            print(mod, flush=True)
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            if "sorryAx" in proc.stdout:
                raise SystemExit("Proof contains sorryAx")
    print("Compiled. The final equality still requires a proof of Ranking.Exhaustion.")


if __name__ == "__main__":
    run()

