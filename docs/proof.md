# Following the proof

The [paper](../papers/uniform.pdf) gives the argument in eight pages. Its [mathematical self-check](../papers/uniform-check.pdf) expands the proof, including the numerical inequalities in the induction. Codex wrote both texts. The [source of the self-check](../papers/uniform-check.tex) is included.

## Why the path can be recovered

Take two assignments of digits for which the same shortest path wins, using a fixed ordering to break ties. Suppose they agree off the path. At a vertex of this path, splice the first assignment before the vertex to the second assignment after it. **The whole path can lose.** The two parts still win their own competitions, from the start to the vertex and from the vertex to the end. This lets us recover the path from the mixed assignment and the vertex. The number of vertices controls how many such encodings are possible.

To see why the first part still wins, follow any competitor up to the first time it tries to use a changed edge. It has reached a vertex of the second part using only unchanged costs. In the original environment it could do no better to that vertex than the winning path, which already passed the cut. Positive costs and the tie rule finish the comparison.

## Where Lean checks each step

| Paper | What to look for |
| --- | --- |
| §2, selection | [Routes](../LatticeFPP/Routes.lean), [Ties](../LatticeFPP/Ties.lean), [Stability](../LatticeFPP/Stability.lean). The ordered cost breaks ties and keeps the initial or final part optimal after the other part changes. |
| §2, capacity | [Hybrid](../LatticeFPP/Hybrid.lean) recovers the path. [Sections](../LatticeFPP/Sections.lean) sums the disjoint codes over keys. |
| §3, blocks | [One](../LatticeFPP/One.lean) counts changes to one digit. [Finite](../LatticeFPP/Finite.lean) bounds the exceptional set. The lower bound on the alphabet size enters here. |
| §§4–5, induction | [Branches](../LatticeFPP/Branches.lean), [Scheme](../LatticeFPP/Scheme.lean) and [Hierarchy](../LatticeFPP/Hierarchy.lean) give the two possible descents and the strict lower bound on image size. [Dyadic](../Passage/Dyadic.lean) handles the constants. |
| §6, intervals | [Scale](../LatticeFPP/Scale.lean) chooses the scale before the graph is given. [Widths](../LatticeFPP/Widths.lean) turns the count into Theorem B. Dividing by the size of the uniform configuration space gives probability. |
| §1, reduction | [PassageTime](../LatticeFPP/PassageTime.lean) restricts the infimum to the box. [Mixture](../LatticeFPP/Mixture.lean), [Average](../LatticeFPP/Average.lean) and [Infinite](../LatticeFPP/Infinite.lean) integrate the offsets and pass to the product law. |
| §1, model | [UniformLattice](../LatticeFPP/UniformLattice.lean) identifies signed steps with undirected neighbors and replaces the half-open interval by the closed interval. The endpoint has zero measure. Unused pairs never appear in a walk. |
| §1, consequences | [Conclusion](../LatticeFPP/Conclusion.lean) allows arbitrary deterministic centering. [Variance](../LatticeFPP/Variance.lean) verifies square integrability and uses the probability outside an interval centered at the mean. |

The dimension in the count is one more than the lattice dimension. Thus the internal lower limit of two includes the one-dimensional lattice. The positive variance constant in the paper is the witness in the proof. The public declaration only asserts its existence.

## Finite examples

Run `python3 scripts/lattice_codes.py` from the repository root with assertions enabled. The [script](../scripts/lattice_codes.py) enumerates every assignment for each example, in two orders for breaking ties. In each row the final column counts mixed configurations in which the whole path lost even though the two pieces were both recovered.

| Vertices | Order | Assignments | Tied minima | Decreases tested | Codes | Changed winner |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 3 | Forward | 64 | 12 | 53 | 158 | 10 |
| 3 | Reverse | 64 | 12 | 67 | 173 | 13 |
| 4 | Forward | 729 | 233 | 614 | 2,255 | 188 |
| 4 | Reverse | 729 | 233 | 807 | 2,388 | 225 |
| 6 | Forward | 6,561 | 2,132 | 7,303 | 25,209 | 4,317 |
| 6 | Reverse | 6,561 | 2,132 | 7,696 | 25,990 | 4,422 |

The small alphabets create ties deliberately. These examples test deterministic selection, lowering and recovery. The large-alphabet probability estimate and the asymptotic conclusion require the proof.

## Proof history and verification

The [proof-history branch](https://github.com/nitromannitol/FPP-variance-lower-bound/commits/proof-history) reconstructs all four saved versions of the Lean development. The times below come from the source records. Each commit has a new description and identifier. The first three are partial stages. The last contains the original libraries, audit files, toolchain and dependency pins.

| UTC | Development |
| --- | --- |
| 13 Dec 2026, 23:36 | Four initial counting files, including the splice argument. |
| 14 Dec, 00:10 | The multiscale count. The splice hypothesis now asks for the relevant indexed points alone. |
| 14 Dec, 00:43 | Finite networks, walks, digit changes and the graph power bound. |
| 14 Dec, 01:17 | Infinite product law, arbitrary interval widths, deterministic centers and the variance bound. |

The original libraries built with Lean 4.32.0 and passed replay with Lean's kernel. The release uses Lean 4.35.0-rc2 for its bundled comparator. The port updated module headers, imports and proof syntax. The mathematical statements stayed the same. The [axiom list](../scripts/Axioms.lean) covers the exported theorems and the six solutions. Both the paper and its self-check are AI-generated. The statement comparisons were also done by AI.
