# Monochromatic subgraphs in Lean

[![Build and verify](https://github.com/sayan-pq/Coloring_normal/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/sayan-pq/Coloring_normal/actions/workflows/build.yml)
[![Comparators](https://github.com/sayan-pq/Coloring_normal/actions/workflows/comparators.yml/badge.svg?branch=main)](https://github.com/sayan-pq/Coloring_normal/actions/workflows/comparators.yml)

Lean formalization of the main results of *A fourth moment phenomenon for asymptotic normality
of monochromatic subgraphs*, by Das, Himwich and Mani. Numbering follows
[arXiv version 2](https://arxiv.org/html/2205.04285v2).

## Verified results

All declarations below are in the `MonochromaticSubgraphs` namespace of
[MonochromaticSubgraphs.lean](MonochromaticSubgraphs.lean).

| Paper | Lean declaration | Result |
| --- | --- | --- |
| Theorem 1.4 | `theorem_1_4` | Bounds the Kolmogorov distance to the standard normal by a normalized join count to the power `1/20`, for at least two colors. |
| Theorem 1.5 | `theorem_1_5` | Bounds the same distance by a constant times the excess fourth moment to the power `1/20`, for at least 30 colors. |
| Theorem 1.7 | `theorem_1_7` | Normal convergence implies convergence of the fourth moment to 3, for at least two colors. |
| Theorem 5.1 | `theorem_5_1` | Bounds each positive integer absolute moment of the standardized count uniformly over the host graph, for at least two colors. |
| §1.1 | `normal_of_fourthMoment` | Fourth-moment convergence to 3 implies normal convergence for at least 30 colors. |
| §1.1 | `normal_iff_fourthMoment` | Normal convergence is equivalent to fourth-moment convergence to 3 for at least 30 colors. |

`MonochromaticSubgraphs.lean` uses finite vertex types `Fin n` and averages
over all functions to `Fin c`. Copy counts deduplicate images by both vertex
and edge sets. Join counts deduplicate unions of copies by the same rule, with
the witnessing copies allowed to repeat. All main results require a connected
pattern of order at least three and a host containing it. The quantitative and
uniform estimates quantify over all such hosts, and their constants depend
only on the displayed numeric parameters. Sequences use zero-based natural
indices. The distributional limit is expressed through CDF convergence at
each real argument.

[Rendered dependency graph](dependencies.svg) · [Graphviz source](dependencies.dot)

An arrow points from a prerequisite to the result that uses it. The graph
follows the paper's proof structure at the level of major steps, with dashed
boxes for outside results and blue boxes for statements in the Lean file.
The Section 4 bridge combines the lower bound in Proposition 4.3, the mixed
moment estimate, and the variance comparison to control the ratio in
Theorem 1.4 by the fourth cumulant. The converse uses the uniform higher
moment bound from Theorem 5.1.

The six original theorem signatures are frozen. For the finite-coloring
martingale bound used in Theorem 1.4, the Lean proof embeds the conditional
increments in a symmetric lattice walk. It bounds the fluctuation of the
stopping time and compares the stopped walk with a deterministic-time walk
whose CDF converges to the standard normal CDF.

## Build and verification

With [Elan](https://lean-lang.org/install/) installed, run:

```sh
lake exe cache get
lake build
```

The project pins Lean and mathlib to v4.19.0. The full build passed with
linter warnings. The module contains no `sorry` placeholders, and Lean's
`#print axioms` reported only `propext`, `Classical.choice`, and
`Quot.sound` for each of the six declarations above.


## Automated verification

Both workflows run on pushes to `main`, pull requests targeting `main`, and manual dispatch.

- **Build and verify** builds the proof module and audits its compiled declarations, including private lemmas, for proof placeholders and safe local axioms.
- **Comparators** checks all six theorem types against [standalone statements and definitions](Verification/Challenge.lean) that import only mathlib. Lean checks definitional equality, unfolding definitions as needed, and checks each proof's transitive dependencies against the three permitted axioms.

The comparator runs on Lean v4.19.0 using Lean's own tools. The comparison checks agreement with the frozen Lean statements. The challenge file is the place to compare those statements with the paper.

After fetching the mathlib cache, run both checks locally.

```sh
lake build MonochromaticSubgraphs Verification.Challenge
lake env lean Verification/Audit.lean
lake env lean Verification/Compare.lean
```
