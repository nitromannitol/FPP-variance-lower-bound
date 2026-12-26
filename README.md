# A variance lower bound for first-passage percolation in every dimension

[![CI](https://github.com/nitromannitol/FPP-variance-lower-bound/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/FPP-variance-lower-bound/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/FPP-variance-lower-bound/actions/workflows/comparators.yml/badge.svg?branch=main)](https://github.com/nitromannitol/FPP-variance-lower-bound/actions/workflows/comparators.yml)

**Codex**, [*Power fluctuations for uniform lattice first-passage percolation*](papers/uniform.pdf) (8 pages, [TeX](papers/uniform.tex)).

Can the variance of the fastest travel time across a random lattice grow more slowly than every positive power of distance in high dimensions?
With independent edge times uniform on $[1,2]$, its variance grows at least as a positive power of the distance along each coordinate axis, in every fixed dimension. The proof counts ways to lower the cost of a shortest path and needs no assumption on the shape of the growing ball.

## The result

Fix an integer $d\ge1$. Give each undirected nearest-neighbor edge of $\mathbb Z^d$ an independent weight uniform on $[1,2]$. For $1\le i\le d$, let $e_i$ be the $i$th coordinate unit vector. For a positive integer $n$, let $T_n^{(i)}$ be the infimum of the sums of edge weights over finite walks from the origin to $ne_i$, counting each traversal. Write $\mathbb P$ and $\operatorname{Var}$ for probability and variance under this law.

**Variance.** There are constants $c_d>0$ and $n_d\ge1$ depending only on $d$ such that for every integer $n\ge n_d$ and every coordinate $i$,

$$
\operatorname{Var}(T_n^{(i)})\ge c_d\,n^{1/(70(d+1))}.
$$

**Theorem A.** Put $\delta=1/(280(d+1))$. For some finite $C_d>0$, for all sufficiently large $n$, uniformly in $i$ and every real center $v$,

$$
\mathbb P\bigl(|T_n^{(i)}-v|\le n^\delta\bigr)\le C_d n^{-\delta}.
$$

In particular, for any deterministic sequence of centers the probability of being outside these intervals tends to one. In fact, for every real radius $r\ge0$ the interval probability is at most $C_d(1+r)n^{-2\delta}$. Taking the center to be the mean and the radius to be $n^{2\delta}/(4C_d)$ puts at least half the probability outside for large $n$. This gives the variance bound with $c_d=1/(32C_d^2)$.

**Theorem B.** Fix a positive integer $d$. For a positive integer $n$, take a finite simple undirected graph with at most $(5n)^d$ vertices and maximum degree at most a positive integer $\Delta$. Choose two vertices joined by a walk and require every walk between them to have at least $n$ edges. Choose an integer $Q\ge(4\Delta)^2$. Give each edge a positive deterministic offset plus an independent uniform digit from $\{0,\ldots,Q-1\}$. Let $\tau$ be the minimum total weight between the two vertices. Put $a=d+1$ and $R=2^{-(15a+9)}$. For all sufficiently large $n$ depending only on $d$, every real $v$ and every $r\ge0$,

$$
\mathbb P\bigl(|\tau/Q-v|\le r\bigr)\le \frac{32Qr+66}{R}\,n^{-1/(140a)}.
$$

For the lattice, a straight walk costs at most $2n$, so it suffices to work inside the box of radius $2n$ in the maximum norm. Splitting each weight into a digit and a remainder gives Theorem A by conditioning on the remainders.

## What was known and what this adds

In one dimension the variance is exactly $n/12$. In the plane, [Pemantle and Peres](https://arxiv.org/abs/math/0404050) proved a logarithmic variance lower bound for exponential weights. [Damron, Hanson, Houdré and Xu](https://arxiv.org/abs/1810.08270) obtained fluctuation lower bounds for general planar laws. The square-lattice results in [FPP-fluctuations](https://github.com/scottnarmstrong/FPP-fluctuations) give the sharper variance order $n^{2/3}$ for the uniform law.

The contribution here is a finite graph count and a Lean proof from that count to an explicit power in **every fixed dimension** for this law. The manuscripts in [FPP-3d](https://github.com/scottnarmstrong/FPP-3d) develop the counting method further and propose broader bounds. This proof leaves the sharp exponent in higher dimensions open.

In the other direction, [Damron, Hanson and Sosoe](https://arxiv.org/abs/1306.1197) give an upper bound of order $n/\log n$ applicable here for $d\ge2$. The lattice paper of Armstrong and Bou-Rabee in [FPP-variance](https://github.com/nitromannitol/FPP-variance) gives an upper bound of order $n^{1-\varepsilon}$ for some $\varepsilon>0$ under a quantitative curvature assumption in the direction considered. We neither assume nor prove that curvature condition.

## Proofs and checks

The [proof guide](docs/proof.md) maps the paper to the Lean files and includes [four stages of the proof](https://github.com/nitromannitol/FPP-variance-lower-bound/commits/proof-history), a [mathematical self-check](papers/uniform-check.pdf) and [exhaustive examples](scripts/lattice_codes.py) on small graphs.

| Paper | Lean proof | Mathlib-only challenge |
| --- | --- | --- |
| Theorem A and deterministic centers | [UniformLattice](LatticeFPP/UniformLattice.lean) | [Lattice](Audit/Lattice/Challenge.lean) |
| All radii, equation (1.3) | [Widths](LatticeFPP/Widths.lean) | [Lattice](Audit/Lattice/Challenge.lean) |
| Variance, equation (1.4) | [Variance](LatticeFPP/Variance.lean) | [Lattice](Audit/Lattice/Challenge.lean) |
| No threshold for subpower fluctuations | [Conclusion](LatticeFPP/Conclusion.lean) | [Lattice](Audit/Lattice/Challenge.lean) |
| Theorem B | [Widths](LatticeFPP/Widths.lean) | [Graph](Audit/Graph/Challenge.lean) |

Codex wrote the paper and Lean proofs. Two AI readings compared the statements independently. No human review is claimed. Lean checks the formal proofs, including the infinite product distribution and the reduction to a finite graph. It does not check the prose, the literature discussion or the translation from the paper to Lean.

The proof libraries use only `propext`, `Classical.choice` and `Quot.sound`. No published FPP theorem is assumed. The six intentional `sorry` placeholders occur only in the challenges, outside the proof imports. The comparator checks the [lattice](Audit/Lattice/Solution.lean) and [graph](Audit/Graph/Solution.lean) solutions against those statements and replays their proofs.

## Build and verify

From the repository root with [Elan](https://github.com/leanprover/elan), Python 3.8 or newer and Git installed, run the following. The final command requires Linux with bubblewrap 0.11.0 (or a version supporting `--clearenv`) and unprivileged user namespaces enabled.

```sh
./scripts/cache.sh
lake build
python3 scripts/check-lean-sources.py
python3 scripts/check-axioms.py
python3 scripts/check-metadata.py
./scripts/verify-comparators.sh
```

[Passage](Passage) contains the counting lemmas. [LatticeFPP](LatticeFPP) contains the graph and lattice arguments. [Audit](Audit) contains the challenges, solutions and configurations. [papers](papers) holds the manuscript and [scripts](scripts) the verification tools. [formalization.yaml](formalization.yaml) lists the precise declarations.

## License and citation

Released under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for credits. Please cite Codex, *Power fluctuations for uniform lattice first-passage percolation* (2026), and give the commit used. [CITATION.cff](CITATION.cff) supplies the software citation.
