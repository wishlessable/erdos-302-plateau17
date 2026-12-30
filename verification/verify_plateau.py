"""Replay all equality certificates and both neighbouring strict increases.

Run python verify_plateau.py [project_directory] with Python 3.9 or later.
Only the standard library is needed. This reads the generated data in the
Lean sources and formal/runs. It does not elaborate Lean or verify source code.

The mathematical input is the scaling lemma. For p prime and p > 2m, any
forbidden triple up to mp that touches a multiple of p consists entirely
of multiples of p. The scaled block therefore contributes exactly the
increment at m to the increment at mp.
Local certificates use the disjoint triple replacement lemma.
"""

import argparse
from collections import Counter
import json
from math import gcd
from pathlib import Path
import re

A = 2233365172411075715793213143109377336206026306026232679843983132615124316704522513
K = 17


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


def check_power(p, a, exponent, residue, trace):
    require(residue == pow(a, exponent, p), f"Wrong modular power at p={p}")
    for v in map(int, trace.split(",")):
        expected = v*v * (a if exponent % 2 else 1) % p
        require(0 <= v < p and residue == expected, f"Bad power trace at p={p}")
        exponent //= 2
        residue = v
    require((exponent, residue) == (0, 1), f"Incomplete power trace at p={p}")


def check_primes(source):
    """Inductively certify primality using complete Lucas certificates."""
    verified = {2}
    header = r"theorem cert(\d+) : Nat.Prime (\d+) :=\s+step (\d+) (\d+) \[([\d,]+)\]"
    leaf = r"(?:many (\d+) )?\(leaf (\d+) (\d+) (\d+) (\d+) \[([\d,]+)\] cert(\d+)"
    for block in source.split("\n\n"):
        match = re.search(header, block)
        if not match:
            continue
        name, target, p, a, trace = match.groups()
        require(name == target == p, "Inconsistent prime label")
        p, a = int(p), int(a)
        require(p > 2 and p not in verified, f"Unexpected prime node {p}")
        check_power(p, a, p-1, 1, trace)
        product = 1
        for k, pp, aa, q, r, trace, cert in re.findall(leaf, block):
            require(int(pp) == p and int(aa) == a and q == cert, f"Bad leaf at p={p}")
            q, r, k = int(q), int(r), int(k or 1)
            require(q in verified and k > 0 and (p-1) % q == 0, f"Bad divisor at p={p}")
            check_power(p, a, (p-1)//q, r, trace)
            require(gcd(r-1, p) == 1, f"Lucas test failed at p={p}, q={q}")
            product *= q**k
        require(product == p-1, f"Incomplete factorization at p={p}")
        verified.add(p)
    return verified


def check_exchanges(root, source):
    """Check exact local exchanges via products of two divisors of each vertex."""
    path = root / "search" / "exchange.json"
    if not path.is_file():
        return set()
    verified = check_primes(source("LocalPrimes"))
    from math import prod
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
        require(f"theorem flat : f {n} = f {n-1} :=" in source("Exchange"),"Exchange statement")
        proven.add(n)
        print(f"f({n-1}) = f({n})    {len(groups)} disjoint triples, {len(keep)} retained vertices, "
              f"{len(old)} old incident triples")
    return proven


def main(root):
    def source(name):
        return (root / "Erdos302" / f"{name}.lean").read_text(encoding="utf-8")

    flat = check_exchanges(root, source)
    leaves, lifts = check_base(root, 2183, 381)
    flat.add(2183)
    for block in source(f"RunsBases{K}").split("theorem flat")[1:]:
        m, cap = map(int, re.search(r"FileProof\.testUpper (\d+) (\d+)", block).groups())
        require(block.startswith(f"{m} : f {m} = f {m-1} :="), "Unexpected base")
        require(f"testLower {m-1} {m-1-cap}" in block, f"Mismatched bound at m={m}")
        for suffix in ("-proof.txt", "-projection.txt", ".json"):
            require(f'"b{m}{suffix}"' in block, f"Missing data reference at m={m}")
        n, k = check_base(root, m, cap)
        leaves += n
        lifts += k
        flat.add(m)

    primes = check_primes(source(f"RunsPrimes{K}"))
    runs = source(f"Runs{K}")
    require(f"theorem plateau{K} : f {A} = f {A+K} :=" in runs, "Bad theorem endpoints")
    steps = runs.split("theorem step")[1:]
    require(len(steps) == K, f"Expected {K} steps")
    used = set()
    def check_chain(block, lemma, base, target, certified):
        factors = re.findall(lemma + r" \(m := (\d+)\) \(by decide\) cert(\d+)", block)
        require(factors, f"No factors for {target}")
        v = base
        for m, p in reversed(factors):
            p = int(p)
            require(v == int(m) and p in certified and p > 2*v, f"Bad scaling at {target}")
            v *= p
            used.add(p)
        require(v == target, f"Wrong product at {target}")

    for j, block in enumerate(steps, 1):
        require(block.startswith(f"{j-1} : f {A+j} = f {A+j-1} :="), f"Bad step {j}")
        v = int(re.search(r" flat(\d+)", block)[1])
        require(v in flat, f"Unverified base at step {j}")
        if "spacing_of_list" in block:
            ps = json.loads(re.search(r"spacing_of_list (\[[0-9, ]+\])",block)[1])
            require(ps and all(p in primes for p in ps), "Missing interior prime")
            require(ps == list(map(int,re.findall(r"cert(\d+)", block))), "Inconsistent prime list")
            ds, total = {1}, v
            for p in ps:
                total *= p
                ds.update([p*x for x in ds])
                used.add(p)
            ds = sorted(ds)
            require(total == A+j, "Wrong product for gap certificate")
            require(all(2*v*x <= y for x,y in zip(ds,ds[1:])), "Interior divisor gap")
        else:
            check_chain(block, "transfer_flat", v, A+j, primes)
    print(f"{len(flat)} bases, {leaves} leaves, {lifts} lifted rows")
    print(f"{len(used)} target primes, {len(primes)} primes including dependencies")
    print(f"PASS  f({A}) = ... = f({A+K})")

    # The complete intervals through 5 have no forbidden triple.
    # This proves an increment of one at each of these two small indices.
    used.clear()
    extra = check_primes(source(f"EndpointPrimes{K}"))
    text = source(f"Exact{K}")
    for side, target in (("left", A), ("right", A+K+1)):
        header = f"theorem {side}_growth : f {target} = f {target-1} + 1 :="
        require(text.count(header) == 1, f"Missing {side} endpoint")
        block = text.split(header)[1].split("\n\n")[0]
        m = int(re.search(r" grow(\d+)", block)[1])
        require(1 <= m <= 5 and all(b*c % (b+c) for c in range(2, m+1)
                                   for b in range(1, c)), f"Bad growth base {m}")
        if "spacing_of_list" in block:
            require(m == 1, "Unexpected divisor certificate")
            ps = json.loads(re.search(r"spacing_of_list (\[[0-9, ]+\])", block)[1])
            require(ps and all(p in extra for p in ps), "Unproved endpoint factor")
            require(ps == list(map(int, re.findall(r"cert(\d+)", block))), "Bad prime list")
            ds, total = {1}, 1
            for p in ps:
                total *= p
                ds.update([p*x for x in ds])
                used.add(p)
            ds = sorted(ds)
            require(total == target, "Wrong endpoint product")
            require(all(2*x <= y for x,y in zip(ds,ds[1:])), "Spacing failed")
            print(f"{side}: checked {len(ds)} distinct divisors, all successive ratios >= 2")
        else:
            check_chain(block, "grow", m, target, extra)
        print(f"PASS  f({target}) = f({target-1}) + 1")
    print(f"Endpoints: {len(used)} target primes, {len(extra)} primes including dependencies")
    print(f"PASS  exactly {K} zero increments, {K+1} equal consecutive values")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, nargs="?", default=Path(__file__).resolve().parent)
    main(parser.parse_args().root)
