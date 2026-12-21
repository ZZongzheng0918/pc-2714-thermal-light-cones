# Thermal propagation across a moving buffer

Zongzheng Zhang · Tsinghua University · 21 December 2026

[Research note 35](output/pdf/thermal-buffer-v35.pdf) · [中文证明导读](ProofGuide.md) · [Source](src/main.tex) · [Checks](checks/verify.py)

## Results and limits

Theorem 1 gives an analytical argument for polynomial decay of the symmetric Gibbs-weighted commutator of two single-site contractions up to time $cr/(1+\log\log(e+r))^\kappa$ at $\alpha=5/2$, for any fixed $\kappa>(5-\sqrt{13})/6$. It allows arbitrary one-dimensional two-site interactions within the strength bound at fixed positive temperature. The strict threshold in [note 34](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/9257eb0587decbc0f21ea469c353ab547cd18956/research/v34) was $1-1/\sqrt2$. Neither the limiting value nor uniformity of the constants as the threshold is approached is asserted.

Theorem 2 propagates a small-power Gibbs norm through a moving buffer with a controllable Hilbert error. Lemma 5 bounds the conditional cost of the filter remainder on both exterior strips. Section 7 uses these two inputs in the local entropy iteration. This argument depends on earlier analytical notes and needs independent review.

For a saturated chain in a fixed nonzero transverse field, Theorem 9 eliminates every explicit projection jump from the signed response of note 34, equation (39). Conjugating future tests by the swap changes the integral. It preserves the terminal direction and the original branch probability. Only crossing bonds shorter than $\lceil\eta_j^{-4}\rceil$ are needed in the explicit commutator. Proposition 10 permits a moving cut and restricts the input of the integral to a smooth high part of the actual suffix likelihood. The true history retains all interactions. The new sufficient estimate (55) remains open on long, rare branches.

This is a **partial analytical result**. The unrestricted endpoint linear window and the full registered Lean problem are open here. The two-copy discussion draws on [#3882](https://github.com/OpenRSI-Foundation/physics-commons/issues/3882) and [#3925](https://github.com/OpenRSI-Foundation/physics-commons/issues/3925). The clipping argument uses input from [#851](https://github.com/OpenRSI-Foundation/physics-commons/issues/851) via note 33.

## Reproduction

Run `python -I -B reproduce.py` here with NumPy and SciPy installed. It verifies SHA-256 digests, matches the audit with the named auxiliary theorems and repeats the following checks. The repository uses the shared formal directory. The standalone archive includes its own copy.

| Table | Rows | Scope |
| --- | ---: | --- |
| [steps](records/steps.csv) | 24 | Exact rational comparisons with rounded display and upward rounding of the next incoming exponent |
| [multipliers](records/multipliers.csv) | 96 | Weighted multiplication, Schatten moments and a smooth cutoff in two to five spins |
| [exteriors](records/exteriors.csv) | 64 | Domination and signs of conditional entropies on both exteriors |
| [responses](records/responses.csv) | 96 | Two terminal vector integrals, both test outcomes, both cut orders, generator split and normalization |

The last table uses three and four spins. The modified integral uses conjugated tests and unmodified rotations. The split at length two is checked at the generator level. A separate one-copy identity on the same 96 paths advances the cut from 1 to $z$ at the test. It removes row crossings of lengths one and two in the continuation and recombines both spectral parts at a diagnostic cutoff of 0.4. The reported errors test identities and give no asymptotic estimate for (55).

Use `--tex` to rebuild the paper with pdfLaTeX. With a separately authorized copy of the task, use `--challenge PATH_TO_CHALLENGE` to regenerate the local Lean input. Add `--lean` to compile with Lean 4.35.0 and matching Mathlib. The 964 auxiliary statements include 36 new ones in Buffer35. The official checker is separate. The main analytical theorems are not formalized.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with analysis, writing, verification and formalization.
