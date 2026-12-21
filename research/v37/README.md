# Rare signals on thermal projection histories

Zongzheng Zhang · Tsinghua University · 21 December 2026

[Research note 37](output/pdf/rare-histories-v37.pdf) · [中文证明导读](ProofGuide.md) · [Source](src/main.tex) · [Checks](checks/verify.py)

## What is proved in this argument

Start from a single-site contraction times the Gibbs square root. Interleave true rotations of either sign with selected outcomes of the orthogonal dressed prefix tests. Theorem 1 gives a bound independent of the total time. For a detector $0\le F\le 1$ supported on a Gibbs event of probability at most $e^{-D}$, the **unnormalized** output after $m$ selections obeys

$$
\|F^{1/2}Y\|_2\le C\exp[-c\min\{D,D^2/(1+m)\}].
$$

The main input is the quadratic log cost of a projection in Proposition 3. The proof uses a norming functional of the chosen output. Equation (11) keeps the sign of its overlap with the rejected input. Theorem 5 gives an aggregate bound for an adaptive binary tree, charging a split according to the mass carried by both children.

Theorem 6 revisits [note 36, equations (35)–(38)](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/d8a82aaf9b7b4c922d47b24b62269a221fd4a1aa/research/v36/output/pdf/small-powers-v36.pdf). A global projection can be constructed at every time. Its support can include the full chain. The previous construction gives a suffix projection on a more restricted time segment.

For $\alpha=5/2$, Theorem 7 replaces $m$ in the concentration bound by the number $b$ of edges outside the dyadic separation hypothesis (23). This part uses the earlier analytical crossing bound from note 36. The proof first separates the two matrix orientations and then removes positive tests and complements in opposite orders. Theorem 8 applies this to the saturated chain with fixed nonzero transverse field. For every fixed $A,\delta>0$, branches with whole-path squared norm at least $T^{-A}$ and $b\le T^{2-\delta}$ cannot have the specified large magnetic signal at sufficiently large scale $T$.

Theorem 10 bounds **coherent sums** of all histories with $k$ deviations from a specified schedule, with a common detector. A finite register may be acted on at the deviations. The loss in (35) is $2^k$, independent of the number of possible records and the dimension of the register. For one deviation (36) bounds the sum of absolute amplitudes in a common direction. For multiple deviations (37) controls the trace norm of the amplitude matrix across any split of the ordered indices. Equation (39) constructs one backward projection for a coherent coefficient. These estimates use the full count $m$.

[Two adaptive trees](TwoTrees.md) extends the local survival estimate to a family of inputs. A different continuation may be chosen for each. Equations (A3) and (A4) account for repeated requests on compatible trees. Equation (A5) gives a signed expansion for two sequences stopped at their first exceptional results.

## Limits

**Partial analytical result.** The old survival test is relative to a late insertion. The input can already be very small at that time. Equation (31) quantifies this gap. A coherent sum of comparison calls need not be an orthogonal probability tree. The separation hypothesis still contains a positive double-logarithmic power. The unrestricted linear window at $2<\alpha\le5/2$ and the registered Lean problem remain open here.

Proposition 9 gives a sharpness example for the single-test hypotheses. It uses a single-site input and artificial orthogonal projections fixing the thermal vector. The example is outside the class of actual dressed prefix tests.

## Reproduction

With NumPy and SciPy installed, run `python -I -B reproduce.py` in this directory. It checks file digests, the names in the combined Lean audit and the seven main tables and one additional table.

| Table | Rows | Test |
| --- | ---: | --- |
| [Individual outcomes](records/individual.csv) | 160 | Gibbs transport, both outcomes, duality, defect and signed bounds |
| [Selected paths](records/walk.csv) | 128 | Omission on shortened inputs, backward projections, overlap and squared errors |
| [Trees](records/trees.csv) | 64 | Leaf conditioning, scalar inequality and telescoping with an empirical local coefficient |
| [Rotating planes](records/ladder.csv) | 50 | Exact depth formula, including 25 direct small instances |
| [Projection sequences](records/compression.csv) | 80 | Both orders of deletion and all 3968 binary words of the selected lengths |
| [Two orientations](records/triangles.csv) | 120 | Triangular multipliers, low labels and the joint projection error |
| [Coherent histories](records/coherent.csv) | 96 | Direct expansion, register polynomial, Fourier extraction, phases and trace duality |
| [Adaptive trees](records/frontiers.csv) | 128 | Grafted continuations, mass, trace bound and the signed expansion in the addendum |

The finite tests check identities and inequalities. They do not establish a uniform asymptotic constant. The fixed-power comparison and the analytical propagation results used in the paper require independent review.

Use `--tex` for a three-pass pdfLaTeX rebuild. Use `--challenge PATH_TO_CHALLENGE` with an independently authorized copy of the task to regenerate the local Lean input. Add `--lean` to compile with Lean 4.35.0 and matching Mathlib. The shared formal supplement has 1029 named auxiliary statements, including 29 new ones in Selection37. The standalone archive bundles the relevant sources. The official checker is separate. The analytical theorems have not been formalized in full.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with analysis, drafting, formalization and verification.
