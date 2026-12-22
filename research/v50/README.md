# Velocity selection and coherent transmission on a thermal orbit

Zongzheng Zhang · Tsinghua University · Research note 50 · 22 December 2026

[Paper](output/pdf/velocity-v50.pdf) · [中文导读](ProofGuide.md) · [LaTeX](src/main.tex) · [Lean supplement](formal/Pair50.lean) · [Tables](records)

**Partial analytical result for PC-2714.** We consider the open chain with all positive couplings exactly $J_0 r^{-5/2}$ and fixed positive transverse field and inverse temperature. The results below are conditional on a failure of the fixed-tolerance linear window. The uniform endpoint estimate and the registered challenge remain open.

## Main results

- Theorem 1 upgrades the common vector in [note 49](../v49/README.md) to a scalar velocity on a selected component. The same input travels in a narrow window at every real time of the chosen interval. The proof controls many powers by a truncated resolvent and a summable thermal estimate on spatial shells.
- Theorem 4 identifies the two-time displacement distribution on the actual orbit after an initial smooth position measurement. The position is the sum of complementary Gibbs projections on the Hilbert space of operators.
- Theorem 5 identifies the leading term of the signed test in equation (51) of note 49 at zero threshold. The boundary differences decorrelate. The leading term is the squared norm of a common velocity on the physical trajectory. At positive thresholds we give a lower bound. Proposition 6 adapts the joint reconstruction in equation (66) of note 49 to both inputs.
- Theorem 7 bounds the minimum surviving mass through repeated moving Gibbs tests between two spectral masses of a single velocity operator. Equation (61) recovers its positive first moment by integration in the speed. No velocity filter is used on the measured input in this theorem. Corollary 8 gives near-unit survival in a narrow interval for a filtered component.
- Theorem 9 uses the same measurement history for a continuum of terminal velocities. Equations (68) and (71) give necessary growth of the signed current and of a magnetic square sum even after minimizing over allowed schedules. A uniform upper bound for one admissible choice on each selected block would suffice to exclude the proposed failure.
- Proposition 10 and Corollary 11 give a bounded real generator with a Fourier norm, nested cuts, the stated abstract tail estimates and a divergent speed. It also has large signed correlation and a two-window signal. This is outside the spin model. It explains why a proof using only the specified propagation estimates cannot settle the question.

The analytical arguments use earlier estimates from [notes 4](../v4), [14](../v14), [41](../v41), [47](../v47), [48](../v48) and [49](../v49). They need independent review. The main review points are the two polynomial degrees in (64), accumulation of all step errors in (65), the single-history argument after (70), and the hypotheses retained in the example.

## Verification

Run `python -I -B reproduce.py` in this directory with Python, NumPy and SciPy. It verifies 19 SHA-256 entries, checks the recorded source digest and audits axiom reports for 40 auxiliary statements. It also recomputes 437 rows in nine tables. Add `--lean` with Lean 4.35.0 and matching Mathlib on the search path for a fresh compilation. Add `--tex` with pdfLaTeX available to rebuild the paper under `tmp/rebuild`.

The [Lean record](formal/Pair50.lean.log) includes abstract forward and backward accumulation for finite sequences of contractions. The construction and estimates for the trajectory are analytical. The [finite tests](checks/verify.py) cover identities, noncommuting projections, repeated histories, the cycle example and short Ising chains. The small unselected intervals in [law.csv](records/law.csv) have appreciable discrepancies between the measured and comparison distributions. They test the Fourier identity and the need to preserve operator order. These calculations do not certify asymptotic uniformity. The official checker has no complete solution file in this release.
