"""Shared check helper with counted receipts."""
import sys

FAILS = 0
COUNT = 0


def check(name, ok, info=""):
    """Record one check and print one receipt line."""
    global FAILS, COUNT
    COUNT += 1
    if not ok:
        FAILS += 1
    print(f"[{'ok' if ok else 'FAIL'}] {name}" + (f": {info}" if info else ""))


def finish(script):
    print(f"{script}: {COUNT - FAILS}/{COUNT} checks passed")
    sys.exit(1 if FAILS else 0)
