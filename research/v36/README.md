# Thermal propagation with arbitrarily small double-logarithmic powers

Zongzheng Zhang · Tsinghua University · 21 December 2026

[Research note 36](output/pdf/small-powers-v36.pdf) · [中文证明导读](ProofGuide.md) · [Source](src/main.tex) · [Checks](checks/verify.py)

## Result and open question

For the general one-dimensional chain with two-site interactions bounded by $Jr^{-5/2}$ at fixed positive temperature, the argument in Theorem 1 gives polynomial decay of the symmetric Gibbs-weighted single-site commutator for

$$
|t|\le c_\kappa r/(1+\log\log(e+r))^\kappa
\qquad\text{for every fixed }\kappa>0.
$$

The strict threshold in [note 35](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/88aa4eb2b02aea267c9bab28846b91e3e2405abe/research/v35) was $(5-\sqrt{13})/6$. The new finite iteration removes this positive lower limit. At each target the number of iterations is fixed before the chain length is chosen. The constants can deteriorate with the target. The diagonal observation at the end of Section 8 gives one speed growing more slowly than any positive power of the double logarithm. It gives no bounded speed.

**Partial analytical result requiring independent review.** The endpoint linear time window, the range $2<\alpha<5/2$ and the [registered theorem](https://github.com/OpenRSI-Foundation/physics-commons/issues/2064) remain open here.

## Proof map

* Theorem 3 handles every fixed polynomial duration in the speed by controlling the weighted error integral on the whole interval. The larger norm from composing two half intervals appears inside a small integral.
* Lemma 6 controls the local conditional cost on nested intervals, including radii larger than the receiving box. Proposition 7 uses a growing finite number of delays to pass from $2/(n+6)$ to $2/(n+7)$. Sections 7 and 8 derive Theorems 2 and 1. These arguments rely on earlier notes and the equilibrium input from [#851](https://github.com/OpenRSI-Foundation/physics-commons/issues/851).
* Theorems 8 and 9 concern rare histories in the saturated transverse-field chain. Theorem 8 inserts smooth filters in chronological order. Theorem 9 instead pulls back one terminal witness through the original adjoints. At every eligible cut it identifies a suffix projection of Gibbs probability at most $e^{-D}$. It retains one coherent amplitude up to the square root of the sum of the squared errors, even after many insertions. The eligibility condition still limits the length covered near the terminal window. The probability lower bound on the original forward history may be small.

## An alternative tested after the main paper

The [addendum on exact entropy drops](EntropyDrops.md) gives an obstruction to a uniform signed current bound with vanishing dyadic coefficients for arbitrary inputs close to equilibrium. It uses the true Gibbs marginals. The perturbation encodes long-range correlations at the start, and the transferred entropy is exponentially small in absolute size. This leaves the single-site question open.

## Reproduction

Run `python -I -B reproduce.py` in this directory with NumPy installed. This checks the digests, matches the Lean audit against the named statements and reruns the six main tables and the addendum. The repository uses the shared formal directory. The standalone archive includes its own copy.

| Data | Rows | What is checked |
| --- | ---: | --- |
| [Steps](records/steps.csv) | 133 | Exact rational margins at all layers of each sampled index, displayed as decimals |
| [Smoothing](records/reset.csv) | 128 | Rectangular and rank-deficient matrices with a finite smooth cutoff |
| [Spatial averages](records/averages.csv) | 160 | Positive drops and the two spatial counting bounds |
| [Rotations](records/blocks.csv) | 48 | One-piece Duhamel identity and Hilbert error budget in four to five spins |
| [Histories](records/histories.csv) | 72 | State-dependent telescoping, entropy identity and product of norm ratios |
| [Backward witnesses](records/dual.csv) | 96 | Projection cost, signed amplitude and all 2784 nonempty sublists in three to six spins |

The addendum has [104 further rows](records/drop.csv) from a [separate check](checks/drop.py), including 32 comparisons with full diagonalization of the active blocks.

The last two tests in the main table use diagonal selection masks, small illustrative thresholds and finite matrix references. The backward test constructs the span by singular value decomposition and uses both aligned and arbitrary terminal directions. It compares errors against the measured defects, which need not be small. No finite diagnostic implies asymptotic decay.

Use `--tex` for a three-pass pdfLaTeX rebuild. Use `--challenge PATH_TO_CHALLENGE` with an independently authorized copy of the task to assemble the local Lean file. Add `--lean` to compile with Lean 4.35.0 and matching Mathlib. The 1000 auxiliary theorems include 36 new ones in Cascade36. The formal supplement checks scalar arguments and parameter choices. It does not formalize the analytical theorems of this paper or pass the official full-solution checker.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with research, drafting, formalization and numerical verification.
