# Two disjoint frequency windows for thermal propagation

Zongzheng Zhang · Tsinghua University · Research note 49 · 22 December 2026

[Paper](output/pdf/packets-v49.pdf) · [中文导读](ProofGuide.md) · [LaTeX](src/main.tex) · [Auxiliary Lean file](formal/Pair49.lean) · [Tables](records)

**Partial analytical result.** The fixed-speed statement for the positive saturated Ising chain at $5/2$ is open here. This supplement does not supply the registered Lean proof.

### What changed

* For general two-body chains, Theorem 1 relates the thermally weighted commutator to a time-averaged sum of leakage probabilities across nested cuts. Either of two signed tests with disjoint frequency supports is comparable in positive supremum to that averaged growth rate. This is a sufficient criterion. The uniform upper bound needed to use it is open.
* For the positive saturated Ising chain at $5/2$, Theorem 5 selects orthogonal pairs of filters of a single physical probe. Proposition 6 dominates their positive mixtures by the initial time orbit. Theorem 7 tests the same planes at many step lengths. Theorem 8 forces large signed correlations between outputs at widely separated resolutions if a fixed-speed window fails.
* Theorem 9 takes an independent approach in real time. It selects an actual time and one vector approximating the position increments per unit time throughout a growing interval of scales, including nearby intervals that omit the chosen point. Theorem 10 uses the same vector at different subdivisions.
* Proposition 11 and the identity example in Section 13 show why the earlier reconstruction cost can be large even at zero speed. Equation (66) lets the synthesis discard the stationary Gibbs direction and use two position moments. Equations (51) and (66) are open upper-bound tests.

Sections 1–4 use a symmetric least-squares metric. Sections 5–13 use the transported cuts of the earlier notes, independently of nestedness. The appendix in Section 14 lists the numerical scope. The paper links to the previous estimates on which the endpoint arguments depend.

### Verification

From this directory run `python -I -B reproduce.py` with Python, NumPy and SciPy. This checks SHA-256 entries, the source digest and the recorded axiom output of 36 auxiliary Lean statements. It also recomputes the seven tables and compares them with the 432 saved rows. Use `--lean` to compile again with Lean 4.35.0 and a matching Mathlib available on the Lean search path. Use `--tex` to build a local copy of the paper with pdfLaTeX.

[The numerical tests](checks/verify.py) include finite Ising chains, complex Hamiltonians, and matrix examples with repeated frequencies. The fixed-state test uses exactly the chain's Gibbs square root. The centering and averaging diagnostics use test matrices and do not construct the correction in the proof. The tests verify specific identities and inequalities. They do not prove uniformity as the chain grows. The [Lean record](formal/Pair49.lean.log) is for the algebraic supplement only.
