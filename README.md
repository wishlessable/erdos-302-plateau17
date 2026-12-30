# An exact seventeen-step plateau in Erdős Problem 302

**Shuwen Chen** · Preprint · 30 December 2026

[Read the paper](plateau17.pdf) · [LaTeX source](plateau17.tex) · [Lean theorem](Theorem.lean) · [Independent Python checker](check.py) · [Sources and prior work](SOURCES.md)

Let $f(n)$ be the largest size of a subset of $\{1,\ldots,n\}$ containing no **three distinct** integers $a,b,c$ with $1/a=1/b+1/c$. This is [Erdős Problem 302](https://www.erdosproblems.com/302), also recorded as [OEIS A390395](https://oeis.org/A390395).

For the integer

```text
A = 2233365172411075715793213143109377336206026306026232679843983132615124316704522513
```

the result is

$$
f(A-1)+1=f(A)=f(A+1)=\cdots=f(A+17)=f(A+18)-1.
$$

Thus the entire level set of $f(A)$ consists of **eighteen consecutive integers**. Its seventeen internal increments vanish, and both adjacent increments equal one.

To the best of our knowledge, this is the longest explicitly exhibited plateau for this function. The [search notes](SOURCES.md#scope-of-the-record-statement) explain the comparison and its limits. The theorem determines neither the common value nor a global upper bound on plateau lengths. It leaves the asymptotic density question open.

## Verify the theorem in Python

From the repository root with Python 3.9 or later, run

```sh
python -I -S -B -O check.py --check-tex
```

Use `python3` if that is your Python 3 command. This takes only the standard library and the included data. It runs offline. The `-O` flag is intentional. The checker uses explicit failures and works with Python assertions disabled.

The checker reconstructs the 19 factorizations and three local exchanges from the paper. It verifies 590 primes including 2, all 101 adjacent divisor comparisons, 10,661 projected rows and 13,476 terminal inequalities in 19 proof trees. It then compares the resulting data with the two search summaries. The optional `--check-tex` also compares the four tables and marked constants with the LaTeX source. Use `--emit-tex` to print the data blocks.

A successful run ends with

```text
PASS  f(A-1)+1 = f(A) = ... = f(A+17) = f(A+18)-1
A = 2233365172411075715793213143109377336206026306026232679843983132615124316704522513
PASS  agreement with both search summaries
PASS  marked constants and all four tables agree with the LaTeX source
```

If a later check fails, the program exits with an error. Check the exit status and the final line.

## Verify the theorem in Lean

Install [Elan](https://github.com/leanprover/elan) and Git. The project pins Lean 4.24.0 and mathlib commit [`f897ebcf72cd`](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). Initial dependency setup requires network access. Run the following commands from the repository root. The cache command requests the imports used by this project.

```sh
cd verification
lake exe cache get Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.GCDMonoid.Nat Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.Order.Field.Rat Mathlib.Data.Finset.Card Mathlib.Data.Finset.Max Mathlib.Data.Finset.Powerset Mathlib.Data.List.Sublists Mathlib.Data.Nat.GCD.Basic Mathlib.Data.Nat.Prime.Basic Mathlib.NumberTheory.LucasPrimality Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake build
lake env lean -DwarningAsError=true ../Theorem.lean
cd ..
```

The last Lean command checks three declarations in `Erdos302.Paper17`.

| Declaration | Meaning |
| --- | --- |
| `main_theorem` | The two outer increments and all eighteen equal values |
| `level_set` | For every natural number $n$, $f(n)=f(A)$ if and only if $A\le n\le A+17$ |
| `rational_level_set` | The same equivalence for the greatest attainable cardinality with the equation interpreted in $\mathbb{Q}$ |

The formal proof uses `native_decide` for parts of the finite covering computation. The full theorem reports `Lean.ofReduceBool` and `Lean.trustCompiler` in addition to `propext`, `Classical.choice` and `Quot.sound`. The two endpoint growth theorems report only the latter three. The independent Python implementation checks integer certificates without calling Lean or reading its source or logs. Both approaches use the same underlying witnesses and finite proof data.

## Where to look

| Part of the paper | Formal development or data |
| --- | --- |
| Definition and rational maximum | [Erdos302.lean](verification/Erdos302.lean) |
| Separation and transfer | [ExtendSpacing.lean](verification/Erdos302/ExtendSpacing.lean), [ExtendFamily.lean](verification/Erdos302/ExtendFamily.lean), [Divisors.lean](verification/Erdos302/Divisors.lean) |
| Consecutive factorizations | [solution.json](verification/search/solution.json), [Runs17.lean](verification/Erdos302/Runs17.lean) |
| Local exchanges | [Local.lean](verification/Erdos302/Local.lean), [Exchange.lean](verification/Erdos302/Exchange.lean), [exchange.json](verification/search/exchange.json) |
| Finite covers | [RunsBases17.lean](verification/Erdos302/RunsBases17.lean), [Dual.lean](verification/Erdos302/Dual.lean), [certificate data](verification/formal/runs) |
| The six trees at 2183 | [Exchange2183.lean](verification/Erdos302/Exchange2183.lean), [Base2183.lean](verification/Erdos302/Base2183.lean) |
| Exact boundaries | [Exact17.lean](verification/Erdos302/Exact17.lean), [Theorem.lean](Theorem.lean) |

## Other checks

From the repository root, the following commands run the earlier independent checks and compare generated Lean files with the archived sources.

```sh
python -I -S -B -O -X utf8 verification/verify_data.py --steps 17 --start 2233365172411075715793213143109377336206026306026232679843983132615124316704522513
python -I -S -B -O -X utf8 verification/verify_plateau.py
python -I -S -B -X utf8 verification/search/emit.py --check
```

The original [development notes](verification/README.md) are in Chinese and use $B$ for the paper's $A$. They give optional instructions for reconstructing the search and converting earlier certificates. Reproducing the search is unnecessary for verification.

The [comparison script](check_public_302.py) is separate from the theorem. Its offline mode proves the six-step upper bound for plateaus ending by 10,000 in Appendix B. Default mode additionally retrieves three pinned data files, checks their SHA-256 digests and scans the public tables. No downloaded code is executed.

```sh
python -I -S -B -O check_public_302.py --offline
python -I -S -B -O check_public_302.py
```

## Rebuild the PDF and cite the work

The single-file LaTeX source contains all four tables and the bibliography. With Tectonic installed, run `tectonic plateau17.tex`. Alternatively run a current XeLaTeX twice. To check the original distribution before rebuilding anything, run `python -I -S -B check_files.py`. A locally rebuilt PDF can have a different checksum.

> Shuwen Chen. *An exact seventeen-step plateau in Erdős Problem 302*. Preprint, 30 December 2026.

[Citation metadata](CITATION.cff) · [Certificate provenance](SOURCES.md) · [Contact the author](mailto:chenshuwen0523@gmail.com)
