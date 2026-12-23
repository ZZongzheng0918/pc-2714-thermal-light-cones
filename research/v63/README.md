# How quickly can a thermal cut record acquire information?

Zongzheng Zhang · Tsinghua University · 23 December 2026

[Paper, 14 pages](output/pdf/velocity-v63.pdf) · [中文导读](ProofGuide.md) · [Source](src/main.tex) · [Lean](formal/Pair63.lean) · [Tables](records)

**Partial analytical result for PC-2714.** The paper studies the homogeneous transverse-field Ising chain with all couplings $J_0|i-j|^{-5/2}$ at fixed positive field and inverse temperature. The unrestricted endpoint, including the full homogeneous case, and the registered Lean theorem remain open. Independent review is needed. The argument uses earlier estimates, especially [41](../v41), [42](../v42), [43](../v43), [47](../v47), [51](../v51), [61](../v61) and [62](../v62).

## What changes from note 62

* **Theorem 1, pp. 2–5.** Compare the same translated tree at two times, without inserting observations into the physical orbit. Put $A_s=(1+|s|)\log^\kappa(e+|s|)$ for any fixed $0<\kappa\le1/2$. At binary resolution $b\ge A_s$ the grid average of the sum of absolute changes of signed entropy gains is at most $C\sqrt{A_s/b}\log(eb/A_s)$. Summing down to resolution one costs $O(1+\log(1+|s|))$ uniformly in the enclosing volume and smallest probability.
* **Proposition 4 and Theorem 5, pp. 6–7.** The selected shell cost on p. 17 of note 62 admits a bound for arbitrary postselection. On a putative failure sequence the signed thermal scores give a stronger necessary history. At least $\exp(c v^2)$ binary levels must have positive mean net gains for velocity $v=n/T$. Each level can omit both endpoints of its own history for time $b/\log^m(e+b)$, with fixed $m>2+\kappa$. Signs refer to the net change of a split gain after averaging. No sign is imposed on an individual time derivative.
* **Proposition 6 and Corollary 7, pp. 8–9.** The maximal equilibrium spectral mass in a window of radius $1/T_J$ multiplies the bound from the conditional information. Equation (26) combines this with the previously grouped bulk overlap estimate.
* **Proposition 8, p. 10.** On a single three-site orbit the same split takes both signs. The proof gives an explicit region $0<h,\beta\le10^{-7}$ for $J_0=1$. Larger parameter values on p. 14 are numerical examples.
* **Theorem 9 and Corollaries 10–11, pp. 11–13.** At any fixed $0<h<J_0$ a globally rotated spin can have a large response and a large shell sum with bounded imaginary-time norms. This uses the packet construction of note 43. A fixed Hilbert neighborhood of these preparations is inaccessible from inputs with sufficiently small initial record cost for the times in Corollary 11. The time depends on a packet scale. The volume may be much larger. This gives no counterexample to the light cone.

The current obstruction is the signed net gain in the middle of the time intervals in (18). The number of available levels can still grow logarithmically with the observation time. Inverting the exponential count therefore still allows a double logarithm.

## Reproduction

From this folder run `python -I -B reproduce.py` with Python and NumPy. It verifies the 17 entries of [SHA256SUMS](SHA256SUMS), audits the saved Lean record and recomputes eight tables with 586 rows. Numerical checks have finite size and finite precision. They do not validate a uniform asymptotic estimate.

| Table | Rows | What it tests |
|---|---:|---|
| [signs](records/signs.csv) | 30 | Two times on each three-spin orbit, two integration stepsizes, exact tracial eigenvalue formula |
| [history](records/history.csv) | 144 | Translated four-spin trees, telescoping, time differences and probability conservation |
| [derivative](records/derivative.csv) | 45 | Complex pairing differentiated independently by finite differences and singular values |
| [resolution](records/resolution.csv) | 35 | Exact reconstruction for noncommuting projections, without a nesting assumption |
| [spectral](records/spectral.csv) | 80 | Detailed balance, equilibrium annihilation and sign of the frequency correction |
| [sampling](records/sampling.csv) | 72 | Gaussian kernel row bound and operator norm for finite positive measures |
| [shells](records/shells.csv) | 72 | Arbitrary postselection and the scalar sum of clipped costs |
| [levels](records/levels.csv) | 108 | Summing a finite section of the modulus and testing the discarded endpoint windows |

With Lean 4.35.0 and the corresponding Mathlib on the search path use `python -I -B reproduce.py --lean` to compile the [32 auxiliary statements](formal/Pair63.lean) again. [Recorded output](formal/Pair63.lean.log) includes the file hash and axiom reports. The formal scope is finite algebra, signed differences, scalar bounds and explicit implications. The operator estimates, the large-volume construction and the registered problem are outside this supplement. Use `--tex` to rebuild with pdfLaTeX under `tmp/rebuild`. The distributed PDF was compiled with Tectonic.
