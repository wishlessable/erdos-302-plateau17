"""Check an exact plateau using only JSON, projection rows and integer trees.

Uses the standard library of Python >=3.9. Does not read any Lean source,
compiled module, solver, verification log or generated modular power trace.
Use python -I -S -B verify_data.py [project_directory_or_zip]
and optionally --steps K --start A to pin the interval.
The arithmetic argument is the isolated block lemma and the disjoint triple
exchange, described in the index. All finite inequalities use integers.
"""
import argparse, json, zipfile
from collections import Counter
from math import gcd, prod
from pathlib import Path

def require(condition, message):
    if not condition:
        raise ValueError(message)


def numbers(data):
    """Unsigned base-32 integers, low digits first, with a continuation bit."""
    value = shift = 0
    for byte in data:
        digit = byte - 48
        require(0 <= digit < 64 and shift <= 45, "Invalid certificate byte")
        value += (digit & 31) << shift
        if digit < 32:
            yield value
            value = shift = 0
        else:
            shift += 5
    require(shift == 0, "Truncated integer")


def check_cover(m, cap, edges, data, initial_no=()):
    """Prove every cover of the projected edges has more than cap labels.

    A row (d, weights) means that the sum of weights on the chosen labels
    is at least d. Each label is either chosen once or absent.
    """
    stream = iter(numbers(data))

    def read():
        n = next(stream, None)
        require(n is not None, f"Unexpected end of proof at m={m}")
        return n

    def group():
        return [read() for _ in range(read())]

    # A chosen label can meet at most two edges of each group.
    rows = []
    for _ in range(read()):
        ids = group()
        counts = Counter(x for i in ids for x in edges[i])
        require(all(c <= 2 for c in counts.values()), f"Bad group at m={m}")
        rows.append(((len(ids) + 1) // 2, Counter(set(counts))))

    # Sum previously proved rows. Removing one occurrence of a label
    # reduces the guaranteed sum by at most one, or zero if known absent.
    def bound(ids, shared, absent=None):
        total, weights = 0, Counter()
        for i in ids:
            d, row = rows[i]
            total += d
            weights.update(row)
        weights.pop(absent, None)
        return max(0, total - sum((weights - shared).values()))

    lifts = read()
    for _ in range(lifts):
        v, left, right, shared = read(), group(), group(), Counter(group())
        if_absent = bound(left, shared, v)
        if_present = bound(right, shared)
        shared[v] += max(0, if_absent - if_present)
        rows.append((if_absent, shared))

    def walk(yes, no):
        require(len(yes) + len(no) < 100, f"Excessive tree depth at m={m}")
        token = read()
        if token > 1:
            v = token - 1
            require(v <= m and v not in yes | no, f"Invalid split at m={m}")
            return walk(yes, no | {v}) + walk(yes | {v}, no)

        # A leaf contradicts a cover of size at most cap. Charge each
        # chosen label scale, then allow every possible excess in full.
        scale = read()
        weights = Counter({v: scale for v in yes})
        total = scale * len(yes)
        i = 0
        for _ in range(read()):
            i += read()
            multiplier = read() or scale
            d, row = rows[i]
            total += multiplier * d
            for x, c in row.items():
                weights[x] += multiplier * c
        excess = sum(max(0, c - scale) for x, c in weights.items() if x not in no)
        require(total > cap * scale + excess, f"Insufficient leaf bound at m={m}")
        return 1

    leaves = walk(set(), set(initial_no))
    require(next(stream, None) is None, f"Trailing proof data at m={m}")
    return leaves, lifts


def check2183(root, edges, cap):
    """Discharge 2183 by two replacements and exhaustive conditional covers."""
    require(cap == 381 and len(edges) == 2440, "Wrong 2183 dimensions")
    path = root / "formal" / "runs"
    results = []
    def case(filename, no=(), extra=()):
        payload = (path / (filename + ".txt")).read_bytes()
        n, k = check_cover(3119, cap, edges + list(extra), payload, no)
        print(f"  2183/{filename}   leaves={n}  lifts={k}")
        results.append((n,k))
    # In a cover C of size <=381 at least one of 330 and 555 is chosen.
    # The old tree implies 572 is absent from any such C.
    case("pair", (330,555))
    case("old", extra=([572], [330,555]))
    # In a row [u,572,v] either u or v is chosen. If w among u,v
    # is chosen, replacing w by 572 preserves the cover and the pair
    # whenever either of q,z is chosen, contradicting the old tree.
    for u,v,x,y,z in ((451,2132,330,780,1230), (403,1364,234,396,558)):
        require([u,572,v] in edges, "Missing 2183 row")
        for w,q in ((u,x), (v,y)):
            require(w not in (330,555,572,q,z), "Unsafe 2183 replacement")
            require(all(572 in e or (q in e and z in e)
                        for e in edges if w in e), "Bad 2183 replacement")
    # Both z's are absent, along with at least one of x,y in each row.
    for i,x in enumerate((330,780)):
        for j,y in enumerate((234,396)):
            case(f"no{2*i+j}", (572,1230,558,x,y))
    return tuple(map(sum, zip(*results)))


def check_base(root, m, cap):
    def data(suffix):
        return (root / "formal" / "runs" / f"b{m}{suffix}").read_bytes()

    # The surviving set witnesses f(m-1) >= m-1-cap.
    omitted = json.loads(data(".json"))
    require(type(omitted) is list and all(type(i) is int and 1 <= i < m for i in omitted)
            and len(omitted) == len(set(omitted)) == cap, f"Bad omission list at m={m}")
    kept = set(range(1, m)) - set(omitted)
    require(len(kept) == m - 1 - cap, f"Wrong witness size at m={m}")
    for c in kept:
        for b in kept:
            if b < c:
                a, remainder = divmod(b * c, b + c)
                require(remainder or a not in kept, f"Forbidden triple {(a, b, c)}")

    # The image of the complement of any legal set covers these edges
    # without increasing its size. A cover needs at least cap+1 labels,
    # proving f(m) <= m-1-cap and hence equality by monotonicity.
    lines = iter(data("-projection.txt").splitlines())
    labels = list(map(int, next(lines).split()))
    edges = []
    for line in lines:
        a, b, c, *edge = map(int, line.split())
        require(0 < a < b < c <= m and b*c == a*(b+c), f"Invalid triple at m={m}")
        require({labels[a], labels[b], labels[c]}.issubset(edge), f"Bad image at m={m}")
        require(all(0 <= x <= (3119 if m == 2183 else m) for x in edge), f"Bad label at m={m}")
        edges.append(edge)
    if m == 2183:
        leaves, lifts = check2183(root, edges, cap)
    else:
        leaves, lifts = check_cover(m, cap, edges, data("-proof.txt"))
    print(f"f({m-1}) = f({m}) = {len(kept)}    leaves={leaves}  lifts={lifts}")
    return leaves, lifts


def check_exchanges(root, verified):
    """Check exact local exchanges via products of two divisors of each vertex."""
    path = root / "search" / "exchange.json"
    if not path.exists():
        return set()
    def good_edge(e, limit):
        a,b,c = sorted(e)
        return 0 < a < b < c <= limit and b*c == a*(b+c)
    def all_incident(z, fs, limit):
        require(all(q in verified for q in fs) and prod(fs) == z, f"Factor list for {z}")
        divisors = {1}
        for q in fs:
            divisors.update([q*x for x in divisors])
        answer = set()
        for u in divisors:
            for v in divisors:
                # u*v runs through every divisor of z squared.
                d, e = u*v, (z//u)*(z//v)
                for r in ((z,z+d,z+e), (z,z-d,e-z)):
                    if good_edge(r,limit):
                        answer.add(tuple(sorted(r)))
        return answer
    proven = set()
    for item in json.loads(path.read_bytes()):
        n, x, y = (item[a] for a in ("n","x","y"))
        require(0 < x < y < n and good_edge([x,y,n],n), f"New edge at {n}")
        remove, keep = {n}, {x:item["xf"], y:item["yf"]}
        groups = [tuple((x,y,n))]
        for c,a,b,fa,fb in item["crowns"]:
            require(good_edge([a,b,c],n-1), f"Invalid auxiliary edge at {n}")
            require(({c,a,b}).isdisjoint(remove | set(keep)), "Overlapping triples")
            groups.append(tuple(sorted((c,a,b))))
            remove.add(c)
            keep[a], keep[b] = fa, fb
        require(len(keep) == 2*len(groups) and remove.isdisjoint(keep), "Exchange cost")
        old = set()
        for z,fs in keep.items():
            for e in all_incident(z,fs,n-1):
                require(not remove.isdisjoint(e), f"Uncovered edge through {z}: {e}")
                old.add(e)
        # On these disjoint triples any valid set uses <= 2 per triple.
        # Retaining all the leaves reaches this cap without growing beyond n-1.
        proven.add(n)
        print(f"f({n-1}) = f({n})    {len(groups)} disjoint triples, {len(keep)} retained vertices, "
              f"{len(old)} old incident triples")
    return proven


def lucas(root):
    """Complete factorizations of p-1 plus the Lucas primality criterion."""
    primes = {2}
    for name in ("lucas.json", "local_lucas.json"):
        path = root / "search" / name
        if not path.exists():
            continue
        cert = json.loads(path.read_bytes())
        for p, (a, qs) in sorted((int(key), val) for key, val in cert.items()):
            require(type(a) is int and 1 < a < p and p > 2, f"Invalid witness at {p}")
            require(type(qs) is list and all(type(q) is int and q in primes and q < p
                                              for q in qs), f"Unknown factor at {p}")
            require(prod(qs) == p - 1 and pow(a, p-1, p) == 1, f"Lucas product at {p}")
            for q in set(qs):
                require(gcd(pow(a, (p-1)//q, p)-1, p) == 1, f"Lucas order at {p}, {q}")
            primes.add(p)
    return primes


def validate(root, expected, start):
    solution = json.loads((root / "search" / "solution.json").read_bytes())
    A, rows, sides = (solution[k] for k in ("start", "rows", "neighbors"))
    K = len(rows)
    require(type(A) is int and A > 0 and K > 0 and len(sides) == 2, "Invalid interval")
    require(expected in (None, K) and start in (None, A), "Interval mismatch")
    primes = lucas(root)
    print(f"Checking A={A}, K={K} with {len(primes)} proven primes")
    flat = check_exchanges(root, primes)
    leaves, lifts = 0, 0
    for base in sorted(set(row[0] for row in rows)):
        require(type(base) is int and base > 1, "Invalid flat base")
        if base in flat:
            continue
        omissions = (root / "formal" / "runs" / f"b{base}.json").read_bytes()
        n, k = check_base(root, base, len(json.loads(omissions)))
        leaves += n
        lifts += k
        flat.add(base)

    # If the distinct divisors of s have successive ratios >= 2*m,
    # the block s,2*s,...,m*s is isolated for all reciprocal triples.
    # Hence Delta(m*s)=Delta(m). See the proof in the project README.
    def check(row, target, is_flat):
        m, *ps = row
        require(all(type(v) is int and v > 0 for v in row), "Nonpositive factors")
        require(m in flat if is_flat else 1 <= m <= 5, f"Base missing at {target}")
        require(all(p in primes for p in ps), f"Unknown prime at {target}")
        require(prod(row) == target, f"Wrong product at {target}")
        divisors = {1}
        for p in ps:
            divisors.update([p*d for d in divisors])
        ds = sorted(divisors)
        require(all(2*m*x <= y for x,y in zip(ds,ds[1:])), f"Spacing failed at {target}")

    for j, row in enumerate(rows, 1):
        check(row, A+j, True)
    # No ordered triple in [1,5] has b*c = a*(b+c).
    require(all((b*c) % (b+c) != 0 for c in range(2,6) for b in range(1,c)), "Base")
    for row, target in zip(sides, (A, A+K+1)):
        check(row, target, False)
    print(f"{len(flat)} flat bases, {leaves} leaves, {lifts} lifted inequalities")
    print(f"PASS  f({A-1}) + 1 = f({A}) = ... = f({A+K}) = f({A+K+1}) - 1")
    print(f"PASS  exactly {K} zero increments, {K+1} equal consecutive values")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, nargs="?", default=Path(__file__).resolve().parent)
    parser.add_argument("--steps", type=int)
    parser.add_argument("--start", type=int)
    args = parser.parse_args()
    if args.project.is_file():
        with zipfile.ZipFile(args.project) as archive:
            validate(zipfile.Path(archive), args.steps, args.start)
    else:
        validate(args.project, args.steps, args.start)
