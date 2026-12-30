"""Independent replay of the finite certificates in the paper (Python 3.9+).

Run python -I -S -B -O check.py in the repository root. No local modules,
external packages, networks, Lean files, compiled traces or logs are used.
The arithmetic starts with the compressed tables in the paper. The two JSON
summaries of the search are read only for final consistency comparisons.
"""
import argparse
from collections import Counter
from itertools import product
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RUNS = ROOT / "verification" / "formal" / "runs"
DATA = ROOT / "verification" / "search"
A = 2233365172411075715793213143109377336206026306026232679843983132615124316704522513
R = 1535804491516720010621261876693755084155348641976481702909880756040914
M = 5612850043302958407155266821779618773122940626369942446262556235301600
T = 397902162926

# Each row gives m_j and all primes in s_j except the last one.
PROFILE = [
    (1, 67, 16649, 192442262857728857, 162370075541213735483),
    (233954293969978,),
    (435, 15005678459695519),
    (308, 75202429, 7823742344428457),
    (2183, 6673, 61400796334711946759),
    (6, 12011, 1040539759341485797, 810931180481356512281749),
    (943, 10424739233621115049720910796779),
    (40, 1929295098675859, 76216311327777673379),
    (1431, 323816557, 643402652728013),
    (1578885406071658,),
    (637,),
    (12,),
    (1075, 2441),
    (9665050421382898,),
    (627,),
    (1952, 103099),
    (527, 16699),
    (630, 331860724661),
    (1, 119363),
]
# j -> (p, q, U, V)
PARAMETERS = {1: (653, 839, 41759, 5113),
              9: (1021, 1303, 72287, 8209),
              13: (1667, 2141, 105019, 12893)}


def check(condition, label):
    if not condition:
        raise ValueError(label)


def read_json(path):
    return json.loads(path.read_bytes())


def lucas():
    """Prove primality by exact order, with complete p-1 factorizations."""
    primes = {2}
    for filename in ("lucas.json", "local_lucas.json"):
        witnesses = read_json(DATA / filename)
        for key in sorted(witnesses, key=int):
            p = int(key)
            a, factors = witnesses[key]
            check(type(a) is int and type(factors) is list
                  and all(type(q) is int for q in factors), ("Lucas types", p))
            check(1 < a < p and prod(factors) == p - 1, ("Lucas input", p))
            check(set(factors) <= primes, ("Lucas dependencies", p))
            check(pow(a, p - 1, p) == 1, ("Lucas exponent", p))
            for q in set(factors):
                check(gcd(pow(a, (p - 1)//q, p) - 1, p) == 1, ("Lucas", p, q))
            primes.add(p)
    return primes


def divisors(factors, power=1):
    columns = [tuple(p**i for i in range(power*e + 1))
               for p, e in Counter(factors).items()]
    return sorted(prod(row) for row in product(*columns))


def check_profile(primes):
    check(len(PROFILE) == 19 and 0 < R < M and A + 1 == R + M*T, "start")
    check(lcm(*(r[0] for r in PROFILE)) == M, "lcm")
    check(PROFILE[0][0] == PROFILE[-1][0] == 1, "endpoint bases")
    full, statistics = [], []
    for j, (m, *prefix) in enumerate(PROFILE):
        check((R + j - 1) % m == 0, ("congruence", j))
        last, rem = divmod(A + j, m * prod(prefix))
        ps = prefix + [last]
        check(rem == 0 and set(ps) <= primes, ("factorization", j))
        check(sorted(set(ps)) == ps, ("factor order", j))
        ds = divisors(ps)
        check(ds[-1]*m == A + j, ("product", j))
        check(all(2*m*d <= e for d, e in zip(ds, ds[1:])), ("spacing", j))
        if j == 5:
            check(last < 2*m*prod(prefix), "exceptional row")
            lo, hi = prefix[0]*prefix[1], prefix[2]
            check((lo,hi) == (12497923049450585907767,810931180481356512281749),
                  "critical divisors")
            check((lo,hi) in zip(ds, ds[1:]) and 64*lo < hi < 65*lo,
                  "critical gap")
            check(all(e*lo >= d*hi for d,e in zip(ds, ds[1:])), "minimum ratio")
        elif 1 <= j <= 17:
            check(all(p > 2*m*prod(ps[:k]) for k, p in enumerate(ps)), ("chain", j))
        full.append([m, *ps])
        statistics.append((j, m, len(ds), tuple(prefix)))
    return full, statistics


def triple(edge, n):
    a, b, c = sorted(edge)
    return 0 < a < b < c <= n and a*(b+c) == b*c


def incident(x, factors, n):
    """All edges on [1,n-1] touching x, enumerating the divisors of x^2."""
    ds = divisors(factors, 2)
    check(prod(factors) == x, ("factor product", x))
    answer = set()
    for d in ds:
        if d <= x:
            continue
        e = x*x//d
        if x+d < n:
            answer.add((x, x+e, x+d))
        if d != 2*x and d-x < n:
            answer.add(tuple(sorted((x-e, d-x, x))))
    check(all(triple(E, n-1) for E in answer), ("incidence", x))
    return answer, len(ds)


def exchange(j, primes):
    p, q, u, v = PARAMETERS[j]
    h, rem = divmod(q-p, 6)
    r = 2*p - q
    t = 2*r - p
    B = u*v
    n, x0, y0 = 2*p*q*B, q*r*B, 2*p*r*B
    check(rem == 0 and h > 0 and n == PROFILE[j][0], ("parameters", j))
    blocks = [(n, x0, y0)]
    facts = [[q, r, u, v], [2, p, r, u, v]]
    forms = []
    for aa, bb in (([t], [2,r]), ([2,2,h], [3,q]), ([2,2,h], [3,p])):
        a, b = prod(aa), prod(bb)
        ell = a*u + b*v
        forms.append(ell)
        blocks.append((a*b*B, a*u*ell, b*v*ell))
        facts.extend((aa+[u, ell], bb+[v, ell]))
    check(all(triple(E, n) for E in blocks), ("exchange triples", j))
    check(len({x for E in blocks for x in E}) == 12, ("disjointness", j))
    check(all(x < n for E in blocks for x in E if x != n), ("range", j))
    centers = {E[0] for E in blocks}
    X = [x for E in blocks for x in E[1:]]
    old, counts = set(), []
    for x, ps in zip(X, facts):
        check(set(ps) <= primes, ("local prime", x))
        check(all(all(k % i for i in range(2, isqrt(k)+1)) for k in ps),
              ("trial division", x))
        edges, count = incident(x, ps, n)
        old.update(edges)
        counts.append(count)
    check(counts == [81,243,27,81,135,81,135,81], ("divisor counts", j))
    w, z = 12*h*r*B, p*t*B
    _, c1, c2, c3 = [E[0] for E in blocks]
    expected = blocks[1:] + [(w,c2,x0), (w,c3,y0), (z,c1,y0)]
    check(len(old) == 6 and old == {tuple(sorted(E)) for E in expected}, ("old edges", j))
    check(all(centers.intersection(E) for E in old), ("uncovered", j))
    cert = dict(n=n, x=x0, y=y0, p=p, s=q, U=u, V=v,
                xf=sorted(facts[0]), yf=sorted(facts[1]), crowns=[])
    for i, row in enumerate(blocks[1:], 1):
        cert["crowns"].append([*row, sorted(facts[2*i]), sorted(facts[2*i+1])])
    print(f"m={n}   4 blocks, {sum(counts)} divisors with multiplicity across X, "
          f"{len(old)} old edges")
    return cert, (j, p, q, u, v, *forms)


def integers(path):
    """Each byte stores five low-order bits and one continuation bit."""
    acc, place = 0, 1
    for byte in path.read_bytes():
        check(48 <= byte <= 111 and place < 2**50, ("encoding", path.name))
        more, digit = divmod(byte-48, 32)
        acc += digit * place
        if more:
            place *= 32
        else:
            yield acc
            acc, place = 0, 1
    check(place == 1, ("incomplete integer", path.name))


def tree(name, edges, cap, excluded=()):
    """Compute the residual demand after all fixed labels have been removed."""
    stream = integers(RUNS / (name + ".txt"))
    get = stream.__next__
    groups = []
    for _ in range(get()):
        indices = [get() for _ in range(get())]
        count = Counter(x for i in indices for x in edges[i])
        check(max(count.values(), default=0) <= 2, ("degree", name))
        groups.append(((len(indices)+1)//2, tuple(count)))
    check(get() == 0, ("unexpected lift", name))
    # The last pending pair is next in the preorder traversal.
    pending = [(frozenset(), frozenset(excluded))]
    margins = []
    depth = 0
    while pending:
        yes, no = pending.pop()
        depth = max(depth, len(yes)+len(no)-len(excluded))
        tag = get()
        if tag >= 2:
            x = tag-1
            check(x not in yes and x not in no, ("repeated branch", x))
            pending.append((yes | {x}, no))
            pending.append((yes, no | {x}))
            continue
        scale = get()
        demand = index = 0
        load = {}
        for _ in range(get()):
            index += get()
            weight = get() or scale
            need, support = groups[index]
            demand += weight * need
            for x in support:
                load[x] = load.get(x, 0) + weight
        # Fixed positive variables pay their full load. Free variables pay
        # scale per available place, plus their entire possible excess.
        residual = demand - sum(load.get(x, 0) for x in yes)
        excess = sum(w-scale for x, w in load.items() if w > scale
                     and x not in no and x not in yes)
        margin = residual - excess - scale*(cap-len(yes))
        check(margin >= 1, ("leaf", name, len(margins)))
        margins.append(margin)
    check(next(stream, None) is None, ("trailing data", name))
    return len(margins), len(groups), depth, min(margins)


def exceptional(edges, cap):
    check(cap == 381 and len(edges) == 2440, "exceptional dimensions")
    # Exactly two rows contain each exchangeable label. Inspect both.
    for a, b, u, v, z in [(451,2132,330,780,1230), (403,1364,234,396,558)]:
        for x, y in ((a,u), (b,v)):
            incident_rows = [set(e) for e in edges if x in e]
            check(len(incident_rows) == 2 and {a,572,b} in incident_rows
                  and {x,y,z} in incident_rows, ("incidences", x))
            check(x not in (330,555,572,y,z), ("replacement", x))
    stats = {"pair": tree("pair", edges, cap, (330,555)),
             "old": tree("old", edges + [(572,), (330,555)], cap)}
    for i, (x, y) in enumerate(product((330,780), (234,396))):
        key = "no" + str(i)
        stats[key] = tree(key, edges, cap, (572,1230,558,x,y))
    return stats


def small(m):
    # Write b=k*u*(u+v), c=k*v*(u+v) with gcd(u,v)=1. This
    # enumerates every sorted triple, with a=k*u*v.
    omitted = read_json(RUNS / f"b{m}.json")
    check(type(omitted) is list and all(type(x) is int for x in omitted),
          ("omission types", m))
    h = len(omitted)
    cover = set(omitted)
    check(len(cover) == h and cover <= set(range(1, m)), ("omissions", m))
    for v in range(2, isqrt(m-1)+1):
        for u in range(1, v):
            if gcd(u, v) == 1:
                for k in range(1, (m-1)//(v*(u+v)) + 1):
                    check(k*u*v in cover or k*u*(u+v) in cover
                          or k*v*(u+v) in cover, ("lower witness", m,u,v,k))
    lines = (RUNS / f"b{m}-projection.txt").read_bytes().splitlines()
    labels = list(map(int, lines[0].split()))
    check(len(labels) == m+1, ("map", m))
    edges = []
    for line in lines[1:]:
        a, b, c, *edge = map(int, line.split())
        check(0 < a < b < c <= m and b*c == a*(b+c), ("triple", m))
        check({labels[a], labels[b], labels[c]} <= set(edge), ("image", m))
        check(len(set(edge)) == len(edge), ("repeated label", m))
        edges.append(tuple(edge))
    if m == 2183:
        stats = exceptional(edges, h)
    else:
        stats = {str(m): tree(f"b{m}-proof", edges, h)}
    leaves = sum(line[0] for line in stats.values())
    value = m-1-h
    print(f"f({m-1}) = f({m}) = {value}    rows={len(edges)}  leaves={leaves}")
    return (m, h, value, len(edges), leaves), stats


def tex_blocks(profile, parameters, bases, trees):
    """Return the marked data blocks used verbatim in the LaTeX source."""
    def row(*fields):
        return " & ".join(map(str, fields)) + r" \\"

    blocks = {"A": str(A), "R": str(R), "M": str(M), "T": str(T)}
    lines = []
    for j, m, count, prefix in profile:
        # A second line is needed only for the two longest lists.
        first = prefix[:2] if j in (0, 5) else prefix
        rest = prefix[len(first):]
        text = r",\;".join(map(str, first)) if first else r"\varnothing"
        lines.append(row(j, m, count, "$" + text + ("," if rest else "") + "$"))
        if rest:
            lines.append(row("", "", "", "$" + r",\;".join(map(str, rest)) + "$"))
        if j in (0, 17):
            lines.append(r"\midrule")
    blocks["profile"] = "\n".join(lines)
    blocks["parameters"] = "\n".join(row(*record) for record in parameters)
    blocks["small"] = "\n".join(row(*record) for record in bases)
    blocks["trees"] = "\n".join(row(r"\texttt{" + name + "}", *numbers)
                                 for name, numbers in trees.items())
    return blocks


def check_tex(blocks):
    source = (ROOT / "plateau17.tex").read_text(encoding="utf-8")
    check("d=12497923049450585907767," in source and
          "e=810931180481356512281749." in source, "TeX critical gap")
    for name, data in blocks.items():
        block = f"% begin-{name}\n{data}\n% end-{name}"
        check(source.count(block) == 1, ("TeX data mismatch", name))
    print("PASS  marked constants and all four tables agree with the LaTeX source")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-tex", action="store_true", help="also compare typeset data")
    parser.add_argument("--emit-tex", action="store_true", help="print marked LaTeX blocks")
    args = parser.parse_args()
    primes = lucas()
    full, profile = check_profile(primes)
    count = sum(e[2] for e in profile)
    check(len(primes) == 590 and count == 120, "arithmetic totals")
    print(f"{len(primes)} primes including 2, {count} divisors, {count-len(full)} gaps")
    exchanges, parameters = zip(*(exchange(j, primes) for j in PARAMETERS))
    small_ms = sorted(row[0] for j, row in enumerate(PROFILE)
                      if j not in PARAMETERS and 1 <= j <= 17)
    check(len(set(small_ms)) == 14 and small_ms[0] >= 2, "small bases")
    bases, trees = [], {}
    for m in small_ms:
        data, stats = small(m)
        bases.append(data)
        trees.update(stats)
    leaves = sum(line[0] for line in trees.values())
    check(leaves == 13476 and len(trees) == 19, "tree totals")
    check(sum(r[3] for r in bases) == 10661, "projection count")
    print(f"{len(trees)} trees, {leaves} certified leaves, no lifted inequalities")
    print("PASS  f(A-1)+1 = f(A) = ... = f(A+17) = f(A+18)-1")
    print(f"A = {A}")

    archived = read_json(DATA / "solution.json")
    check(archived["start"] == A and archived["rows"] == full[1:-1]
          and archived["neighbors"] == [full[0], full[-1]], "archived profile")
    archived_exchanges = read_json(DATA / "exchange.json")
    for rec in archived_exchanges:
        rec["xf"].sort()
        rec["yf"].sort()
        for crown in rec["crowns"]:
            crown[3].sort()
            crown[4].sort()
    check(archived_exchanges == list(exchanges), "archived exchanges")
    print("PASS  agreement with both search summaries")
    if args.emit_tex or args.check_tex:
        blocks = tex_blocks(profile, parameters, bases, trees)
        if args.check_tex:
            check_tex(blocks)
        if args.emit_tex:
            for name, data in blocks.items():
                print(f"% begin-{name}\n{data}\n% end-{name}")


if __name__ == "__main__":
    main()
