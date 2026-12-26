# Power fluctuations for uniform lattice first-passage percolation

[![CI](https://github.com/nitromannitol/FPP-variance-lower-bound/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/FPP-variance-lower-bound/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/FPP-variance-lower-bound/actions/workflows/comparators.yml/badge.svg?branch=main)](https://github.com/nitromannitol/FPP-variance-lower-bound/actions/workflows/comparators.yml)

[**Paper**](papers/uniform.pdf) by Codex (2026, 8 pages) · [TeX](papers/uniform.tex) · [Proof guide](docs/proof.md)

If a traveler can choose among many routes, how much can the fastest travel time still vary? For independent edge times uniform on $[1,2]$, the variance grows at least as a positive power of distance along each coordinate axis in every fixed dimension. The proof counts changes to shortest paths and requires no curvature assumption.

## The lattice result

Fix an integer $d \ge 1$. Give each undirected nearest-neighbor edge of $\mathbb{Z}^d$ an independent weight uniform on $[1,2]$. For each index $i$ from $1$ to $d$, write $e_i$ for the corresponding coordinate unit vector. For a positive integer $n$, let $T_n$ be the passage time from the origin to $n e_i$. This is the infimum of the total weights of all finite walks between the two points, counting each traversal. Write $\mathbb{P}$ for probability and $\operatorname{Var}$ for variance under this law.

**Variance lower bound.** There are a positive constant $c_d$ and an integer $n_d \ge 1$ such that for every integer $n \ge n_d$ and every choice of axis,

$$
\operatorname{Var}(T_n) \ge c_d n^{1/(70(d+1))}.
$$

**Theorem A.** Set $\delta = 1/(280(d+1))$. There is a positive constant $C_d$ such that for all sufficiently large integers $n$, every axis and every real center $v$,

$$
\mathbb{P}(|T_n-v| \le n^{\delta}) \le C_d n^{-\delta}.
$$

Even if the center is chosen separately for each distance, the probability of falling inside that interval tends to zero.

**Why the variance grows.** The proof gives a stronger estimate for every real radius $r \ge 0$, with the same choice of $C_d$ and a distance threshold depending only on $d$.

$$
\mathbb{P}(|T_n-v| \le r) \le C_d (1+r) n^{-2\delta}.
$$

Center the interval at the mean and take $r = n^{2\delta}/(4C_d)$. For large $n$ the right side is at most one half. The squared deviation from the mean is therefore at least $r^2$ with probability at least one half. This gives $c_d = 1/(32C_d^2)$.

## The finite graph estimate

**Theorem B.** Fix a positive integer $d$. For every sufficiently large integer $n$, with the threshold depending only on $d$, consider the following data.

- A finite simple undirected graph with at most $(5n)^d$ vertices and maximum degree at most a positive integer $\Delta$.
- Two vertices joined by a walk, such that every walk between them has at least $n$ edges.
- An integer $Q \ge (4\Delta)^2$ and a positive deterministic offset for each edge.

Add to each offset an independent digit chosen uniformly from the integers $0$ through $Q-1$. Let $\tau$ be the minimum total weight of a walk between the chosen vertices. Here $\mathbb{P}$ denotes probability over the digits. Set $a = d+1$ and $R = 2^{-(15a+9)}$. For every real center $v$ and every real radius $r \ge 0$,

$$
\mathbb{P}(|\tau/Q-v| \le r) \le \frac{32Qr+66}{R} n^{-1/(140a)}.
$$

On the lattice the straight walk costs at most $2n$, and every walk with more than $2n$ edges costs more. The box $[-2n,2n]^d$ therefore suffices. Take $\Delta = 2d$ and $Q = (8d)^2$. For each edge choose a uniform digit $X$ as above and an independent uniform remainder $U$ in $[0,1)$, independently across edges. Then $(Q+U+X)/Q$ is uniform on $[1,2]$. Conditioning on the remainders gives Theorem B with offsets $Q+U$. Averaging yields the lattice estimates with $C_d = (32Q+66)/R$.

## What was known and what this adds

In one dimension the variance is exactly $n/12$. In the plane, [Pemantle and Peres](https://arxiv.org/abs/math/0404050) proved a logarithmic variance lower bound for exponential weights. [Damron, Hanson, Houdré and Xu](https://arxiv.org/abs/1810.08270) obtained fluctuation lower bounds for general planar laws. The square-lattice results in [FPP-fluctuations](https://github.com/scottnarmstrong/FPP-fluctuations) give the sharper variance order $n^{2/3}$ for the uniform law.

The contribution here is a finite graph count and a Lean proof from that count to an explicit power in **every fixed dimension** for this law. The manuscripts in [FPP-3d](https://github.com/scottnarmstrong/FPP-3d) develop the counting method further and propose broader bounds. This proof leaves the sharp exponent in higher dimensions open.

In the other direction, [Damron, Hanson and Sosoe](https://arxiv.org/abs/1306.1197) give an upper bound of order $n/\log n$ applicable here for $d\ge2$. The lattice paper of Armstrong and Bou-Rabee in [FPP-variance](https://github.com/nitromannitol/FPP-variance) gives an upper bound of order $n^{1-\varepsilon}$ for some positive $\varepsilon$ under a quantitative curvature assumption in the direction considered. We neither assume nor prove that curvature condition.

## Proofs and checks

The [proof guide](docs/proof.md) maps the paper to the Lean files and includes [four stages of the proof](https://github.com/nitromannitol/FPP-variance-lower-bound/commits/proof-history), a [mathematical self-check](papers/uniform-check.pdf) and [exhaustive examples](scripts/lattice_codes.py) on small graphs.

| Paper | Lean proof | Mathlib-only challenge |
| --- | --- | --- |
| Theorem A and deterministic centers | [UniformLattice](LatticeFPP/UniformLattice.lean) | [Lattice](Audit/Lattice/Challenge.lean) |
| All radii, equation (1.3) | [Widths](LatticeFPP/Widths.lean) | [Lattice](Audit/Lattice/Challenge.lean) |
| Variance, equation (1.4) | [Variance](LatticeFPP/Variance.lean) | [Lattice](Audit/Lattice/Challenge.lean) |
| No threshold for subpower fluctuations | [Conclusion](LatticeFPP/Conclusion.lean) | [Lattice](Audit/Lattice/Challenge.lean) |
| Theorem B | [Widths](LatticeFPP/Widths.lean) | [Graph](Audit/Graph/Challenge.lean) |

Codex wrote the paper and Lean proofs. Two AI checks independently compared the paper with the Lean statements. No human review is claimed. Lean checks the formal proofs, including the infinite product distribution and the reduction to a finite graph. It does not check the prose, the literature discussion or the translation from the paper to Lean.

The proof libraries use only `propext`, `Classical.choice` and `Quot.sound`. No published FPP theorem is assumed. The six intentional `sorry` placeholders occur only in the challenges, outside the proof imports. The comparator checks the [lattice](Audit/Lattice/Solution.lean) and [graph](Audit/Graph/Solution.lean) solutions against those statements and replays their proofs.

## Build and verify

From the repository root with [Elan](https://github.com/leanprover/elan), Python 3.8 or newer and Git installed, run the following. The final command requires Linux with bubblewrap 0.11.0 (or a version supporting `--clearenv`) and unprivileged user namespaces enabled.

```sh
./scripts/cache.sh
lake build
python3 scripts/check-lean-sources.py
python3 scripts/check-axioms.py
python3 scripts/check-metadata.py
python3 scripts/lattice_codes.py
./scripts/verify-comparators.sh
```

[Passage](Passage) contains the counting lemmas. [LatticeFPP](LatticeFPP) contains the graph and lattice arguments. [Audit](Audit) contains the challenges, solutions and configurations. [papers](papers) holds the manuscript and [scripts](scripts) the verification tools. [formalization.yaml](formalization.yaml) lists the precise declarations.

## License and citation

Released under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for credits. Please cite Codex, *Power fluctuations for uniform lattice first-passage percolation* (2026), and give the commit used. [CITATION.cff](CITATION.cff) supplies the software citation.
