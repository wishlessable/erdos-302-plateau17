# Prior work and certificate provenance

These notes accompany *An exact seventeen-step plateau in Erdős Problem 302* by Shuwen Chen. The literature and table comparison is dated **30 December 2026**.

## Scope of the record statement

The paper uses the following formulation.

> To the best of our knowledge, the plateau in Theorem 1.1 is the longest explicitly exhibited plateau for this function.

Here a plateau of length $k$ has $k$ zero increments, hence $k+1$ equal consecutive values. The statement concerns the extremal function for **pairwise distinct** denominators. Other problems concern arbitrary sums of reciprocals, allow repeated terms, or ask about an asymptotic density. Reports about those questions do not in themselves exhibit a plateau for this function.

The search covered English and Chinese web results, indexed work in arXiv, OpenAlex and DataCite, and public GitHub repositories, issues and notes. Queries combined *Erdős problem 302*, *Erdos #302*, *A390395*, *reciprocal-sum-free* and *reciprocal-triple-free* with *plateau*, *plateaux*, *zero increments*, *consecutive equal values*, *constant intervals*, *arbitrarily long*, *连续零增量* and *十七步平台*. Equivalent statements involving consecutive unit increases of $R(n)=n-f(n)$ were considered as well.

Sources checked included the [problem discussion summary](https://erdosproblems.ai/wiki/problems/unit_fractions/E0302), [Erdős Problem a Day](https://erdosproblemaday.com/problem/302), [MathWorld](https://mathworld.wolfram.com/ErdosProblems.html), [VibeMathed](https://vibemathed.com/problem/reciprocal-triple-free-sets-the-finite-plateau-at-732) and [Rosa's project on Problem 302](https://github.com/davidautentico/erdos_problems_from_jaen/tree/c46b3478ad84390fcd69f9fd6eab1264d64cee85/problems/302). No earlier explicit interval of seventeen or more steps was identified in this search.

The full [official forum thread](https://www.erdosproblems.com/forum/thread/302) could not be accessed directly. Search indexes, Zenodo coverage, historical code revisions and attachments were incomplete. A longer or earlier example could have escaped the search. The mathematics of the exhibited interval is independent of any claim about priority.

## Primary references and table comparison

* [Erdős and Graham, 1980, printed page 37](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=33) gives the historical context. [Problem 302](https://www.erdosproblems.com/302) and [OEIS A390395](https://oeis.org/A390395) identify the distinct-denominator version.
* [Sodelin's large-prime identity](https://github.com/Sodelin/oldest-conjecture-/blob/0d2885f58c5fe6eee8703cdee83a843a1594a7ea/docs/general-identity.md) gives $\Delta f(mp)=\Delta f(m)$ for prime $p>2m$. The [public report at 732](https://github.com/techno-optimist/erdos-frontier-atlas/issues/138) is from the same project. Section 2 proves a sufficient divisor-spacing condition for composite multipliers.
* [Koch's exact table](https://doi.org/10.5281/zenodo.24446808) reaches 1,781. The [OEIS record](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A390/A390395.seq) credits Chai Wah Wu and Sharvil Kesarwani for earlier terms. The [10,000-row data file](https://github.com/bennetkoch/erdos-302/blob/5ccfee4d42ee43c10fc84e4c4646d942540cda27/data/Table_1_to_10000.csv) contains both bounds and exact values.
* [elcontemplador's finite extension](https://github.com/elcontemplador/erdos-302-reciprocal-sets/tree/0072fe838485f307e7320003c731414db5be266e/finite) supplies the 399 consecutive values from 1,782 through 2,180.

The longest runs in the joined exact tables, including the join, have these values. The counts are calculations made for this paper.

| Closed interval | Equal value | Steps | Immediately before | Immediately after |
| --- | ---: | ---: | ---: | ---: |
| 1072 to 1075 | 890 | 3 | 889 | 891 |
| 1642 to 1645 | 1359 | 3 | 1358 | 1360 |

The larger CSV file leaves 2,569 increments blank. The comparison keeps these unresolved. Independently, enumeration by the parametrization in Section 5 gives 15,547 triples through 10,000. The maximum run of integers each occurring as a largest vertex has length six. This supplies the upper bound in Appendix B.

[check_public_302.py](check_public_302.py) contains URLs and SHA-256 digests for the three data files. With no arguments it downloads the files at pinned commits. With a directory argument it reads local copies of `b390395.txt`, `values.txt` and `Table_1_to_10000.csv`. Its `--offline` mode uses none of them. It checks the published table entries and their consistency without replaying the optimality proofs for every table value.

## Numerical inputs used in the proof

All data necessary for the theorem are included. The references below identify prior work and allow the conversions to be repeated.

The general formalization, the even-base search construction and some lower witnesses descend from earlier stages of the same plateau project. The archived [development notes](verification/README.md) describe those stages. The paper derives the parameter formulas for the three exchanges used here and gives a separate arithmetic replay in [check.py](check.py).

The two largest finite bases use numerical certificates from **elcontemplador**, *An exact extension of the reciprocal-triple table*, [commit `0072fe838485f307e7320003c731414db5be266e`](https://github.com/elcontemplador/erdos-302-reciprocal-sets/tree/0072fe838485f307e7320003c731414db5be266e/finite).

| Original file | Use in the supplement |
| --- | --- |
| [table.json](https://github.com/elcontemplador/erdos-302-reciprocal-sets/blob/0072fe838485f307e7320003c731414db5be266e/finite/table.json) | The omission list through 1,951 and the last published omission list, tested anew through 2,182 |
| [1952.xz](https://github.com/elcontemplador/erdos-302-reciprocal-sets/blob/0072fe838485f307e7320003c731414db5be266e/finite/1952.xz) | Converted covering proof for 1,952 |
| [2178.xz](https://github.com/elcontemplador/erdos-302-reciprocal-sets/blob/0072fe838485f307e7320003c731414db5be266e/finite/2178.xz) | Converted conditional tree `old.txt` for the argument at 2,183 |

The input digests are in [sources.json](verification/search/sources.json) and [rebuild2183.py](verification/search/rebuild2183.py). Store the three original files in a local directory named `published` at the repository root to replay the two conversions. These optional checks use only Python's standard library.

```sh
python -I -S -B -X utf8 verification/search/convert_public.py published --check
python -I -S -B -X utf8 verification/search/rebuild2183.py published/2178.xz verification/formal/runs --check
```

The other five trees for 2,183 were constructed for this project. The converted trees are verified against their current projected rows. The proof does not import an extremal value from a published table as an axiom.

The project uses [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) and [mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7), including its [Lucas primality criterion](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/NumberTheory/LucasPrimality.lean). Search code used HiGHS to suggest weights. The proof checks integer inequalities independently of the solver. OpenAI Codex assisted in the computational and writing work, as disclosed in Section 6.

No blanket license is asserted for third-party material.
