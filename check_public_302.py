"""Recount the plateaus in public Erdős #302 tables (2026-12-30).

Python 3.9+, standard library only. Download three immutable GitHub files or
read them from a directory given as the sole argument. No downloaded program
is executed. This checks table entries without assuming or checking the
optimality certificates. Use --offline to enumerate the new triples alone.
"""
import csv
import hashlib
import io
from concurrent.futures import ThreadPoolExecutor
from itertools import groupby
from math import gcd, isqrt
from pathlib import Path
import sys
from urllib.request import Request, urlopen

K = ("https://raw.githubusercontent.com/bennetkoch/erdos-302/"
     "5ccfee4d42ee43c10fc84e4c4646d942540cda27/data/")
E = ("https://raw.githubusercontent.com/elcontemplador/erdos-302-reciprocal-sets/"
     "0072fe838485f307e7320003c731414db5be266e/finite/")
FILES = [
    (K + "b390395.txt", "b127c80e2bad3eb09a3cbd0fd665402b94e91b308c7e0a58161449fd5a131163"),
    (E + "values.txt", "c96ac8b72a4b30bfeca158fd95a7cb36a567ba84d8c72c2f4f4100bbb1b0a2c7"),
    (K + "Table_1_to_10000.csv", "ff249ccd7babff017faac00ffdc0c330cf8e926ea274d6221033dbe21d3e88b4"),
]


def require(ok, label):
    if not ok:
        raise ValueError(label)


def read(source):
    url, expected = source
    if len(sys.argv) == 2:
        raw = (Path(sys.argv[1]) / url.split("/")[-1]).read_bytes()
    else:
        with urlopen(Request(url, headers={"User-Agent": "Public-table-audit/1.0"}), timeout=60) as response:
            raw = response.read()
    require(hashlib.sha256(raw).hexdigest() == expected, "Unexpected file data for " + url)
    return raw.decode("utf-8-sig")


def runs(flags):
    # flags[0] concerns the step from 0 to 1. Return (step count, left, right).
    left = 0
    for flag, items in groupby(flags):
        count = sum(1 for _ in items)
        if flag:
            yield count, left, left + count
        left += count


def longest(flags):
    blocks = list(runs(flags))
    size = max(s for s, _, _ in blocks)
    return [(s, a, b) for s, a, b in blocks if s == size]


def enumerate_tops(limit=10000):
    # Write b = k*u and c = k*v with gcd(u,v)=1 and u<v.
    # Then u+v divides k, and c is a multiple of v*(u+v).
    new = [0] * (limit + 1)
    for v in range(2, isqrt(limit) + 1):
        for u in range(1, v):
            if gcd(u, v) == 1:
                step = v * (u + v)
                for c in range(step, limit + 1, step):
                    new[c] += 1
    return new


def main():
    require(len(sys.argv) <= 2, "Usage: check_public_302.py [--offline | data_directory]")
    new = enumerate_tops()
    necessary = longest(k > 0 for k in new[1:])
    marked = [(a+1, b) for size, a, b in necessary]
    require(sum(new) == 15547, "Unexpected edge count")
    require(marked == [(4895,4900), (6495,6500), (8378,8383)], "Unexpected runs")
    print("Triples through 10000:", sum(new))
    print("Longest consecutive runs of largest vertices:", marked)
    print("Upper bound on plateau steps ending by 10000:", necessary[0][0])
    if sys.argv[1:] == ["--offline"]:
        return
    with ThreadPoolExecutor(3) as workers:
        prefix, extension, intervals = workers.map(read, FILES)
    f = [0]
    for raw, end in ((prefix, 1781), (extension, 2180)):
        for line in raw.splitlines():
            if not line.strip() or line.lstrip().startswith("#"):
                continue
            n, v = map(int, line.split())
            require(n == len(f) and v - f[-1] in (0, 1), f"Invalid prefix at {n}")
            f.append(v)
        require(len(f) == end + 1, "Wrong exact prefix length")
    best = longest(f[n] == f[n - 1] for n in range(1, len(f)))
    require(best == [(3,1072,1075), (3,1642,1645)], "Unexpected exact plateaus")
    require((f[1072], f[1642]) == (890,1359), "Unexpected plateau values")
    for size, a, b in best:
        require(0 < a and b + 1 < len(f) and f[a-1]+1 == f[a] == f[b] == f[b+1]-1, "Boundary")
        print(f"Exact prefix 1..2180 | {size} steps | f({a}..{b})={f[a]} | neighbours {f[a-1]}, {f[b+1]}")

    rows = list(csv.DictReader(io.StringIO(intervals)))
    limit = len(rows)
    require(limit == 10000, "Expected 10,000 CSV rows")
    delta = []
    for n, row in enumerate(rows, 1):
        require(int(row["N"]) == n and new[n] == int(row["new_triples"]), f"Triple count at {n}")
        d = row["delta_f"].strip()
        require(d in {"0", "1", ""}, f"Unknown flag at {n}")
        if n < len(f):
            require(int(row["f_min"]) <= f[n] <= int(row["f_max"]), f"Bound at {n}")
            require(not d or int(d) == f[n] - f[n-1], f"Increment at {n}")
        delta.append(d)
    print("CSV given zeros (step count, left, right)", longest(d == "0" for d in delta))
    print("CSV unresolved increments", delta.count(""))
    print("CSV with no verified +1 (NOT necessarily flat)", longest(d != "1" for d in delta))
    # If n creates no triple, it can be added to every legal subset of [1,n-1].
    # Every zero increment therefore requires at least one new triple.
    print("All 10000 new-triple counts agree with the CSV file.")
    print("No claim about unrestricted records is implied.")


if __name__ == "__main__":
    main()
