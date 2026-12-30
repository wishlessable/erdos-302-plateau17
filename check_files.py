"""Check the distribution's SHA-256 manifest with Python 3.9 or later."""
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re


def verify(root):
    seen = set()
    for line in (root / "SHA256SUMS").read_text("ascii").splitlines():
        digest, name = line.split("  ", 1)
        key = PurePosixPath(name)
        if (name in seen or name == "SHA256SUMS" or name != key.as_posix()
                or key.is_absolute() or ".." in key.parts or ":" in name
                or "\\" in name or not re.fullmatch(r"[a-f0-9]{64}", digest)):
            raise ValueError("Invalid entry: " + name)
        file = (root / key).resolve(strict=True)
        if not file.is_relative_to(root) or not file.is_file():
            raise ValueError("Invalid path: " + name)
        h = sha256()
        with file.open("rb") as f:
            for chunk in iter(lambda: f.read(1024*1024), b""):
                h.update(chunk)
        if h.hexdigest() != digest:
            raise ValueError("SHA-256 mismatch: " + name)
        seen.add(name)
    if not {"plateau17.tex", "plateau17.pdf", "Theorem.lean", "check.py",
            "verification/Erdos302.lean", "verification/formal/runs/old.txt"} <= seen:
        raise ValueError("Incomplete manifest")
    print(f"PASS  {len(seen)} listed files match SHA256SUMS")


if __name__ == "__main__":
    verify(Path(__file__).resolve().parent)
