"""Master reproduction script: runs pure-Python verification and C99 certifier parity + selftest."""
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CODE = ROOT / "code"


def main():
    py = sys.executable
    r1 = subprocess.run([py, "-B", str(CODE / "verify.py")], check=False)
    if r1.returncode != 0:
        sys.exit(r1.returncode)

    r2 = subprocess.run([py, "-B", str(CODE / "crosscheck.py")], check=False)
    if r2.returncode != 0:
        sys.exit(r2.returncode)

    if not shutil.which("gcc"):
        print("FAIL: gcc not present in environment; cannot run code/run_c99.sh", file=sys.stderr)
        sys.exit(1)

    r3 = subprocess.run(["bash", str(CODE / "run_c99.sh")], check=False)
    if r3.returncode != 0:
        sys.exit(r3.returncode)

    print("ALL PASS")


if __name__ == "__main__":
    main()
