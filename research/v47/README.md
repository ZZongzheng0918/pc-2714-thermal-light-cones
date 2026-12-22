# PC-2714 · Propagation beyond the short-time window

[Research note 47, PDF](output/pdf/propagation-v47.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex) · [Lean supplement](formal/Pair47.lean) · [Compilation record](formal/Pair47.lean.log)

**Partial analytical result.** The model is the open positive Ising chain with all bonds $J_0/r^{5/2}$, a fixed nonzero uniform transverse field and fixed positive inverse temperature. The registered problem remains open. The calculations depend on the earlier analytical inputs cited in the paper and need independent review.

## What changes

- Equations (24)–(26) modify the recursion in notes 32 and 36. For every fixed $\kappa>0$, passage from an unrestricted prefix at distance $D\ge C_\kappa T(1+\log(2+T))^\kappa$ costs at most $C_\kappa T/D$. The initial global thermal norm drops out in the estimate on the leftmost sender group. The appendix gives a separate proof at the square root scale.
- Equations (8) and (29)–(32) compare the far part of either oriented displacement with a sum of unit steps. The ordered product retains the exact before and after powers. No joint distribution of spatial positions is assumed.
- At the balanced step (13), equation (12) bounds the oriented operators on thermal inputs by $C_\kappa M^\kappa$ with $M$ of order $\log\log n$. The reconstruction accuracy in (34) can be of order $M^{-\kappa}$. Equations (43)–(47) use a single retained trajectory across all observation schedules and bound the mean square of the removed contribution.
- Equation (53) permits a shorter step and charges only the remaining spatial scales to the equilibrium magnetization and trajectory spectra. It provides no unconditional spectral decay.

Note 36 already allowed an arbitrarily small positive double-logarithmic exponent in the single-site propagation theorem. This note improves the intermediate operator estimates and the two-time test. The constants are not uniform as $\kappa$ decreases. The signed mean on the retained vector in (48) is still uncontrolled. Section 11 is an abstract diagnostic, with no inference of superlinear propagation in the spin chain.

## Reproduce

From this directory run `python -I -B reproduce.py` with NumPy and SciPy installed. It verifies the file manifest, checks the recorded Lean source digest and printed axioms, reruns the seven tables and compares their entries. Use `--lean` with Lean 4.35.0 and the corresponding Mathlib environment configured, or `--tex` to run pdfLaTeX three times under `tmp/rebuild`. The standalone file contains 34 auxiliary algebraic statements. It leaves the operator estimates, thermal arguments and registered theorem unformalized.

| Table | Cases | Test |
|---|---:|---|
| [Thermal spin chains](records/spin.csv) | 48 | Both spatial signs and the exact displacement telescope |
| [Gibbs cut phases](records/phase.csv) | 38 | First moment and cancellation of the interpolation error |
| [Joint cost](records/dual.csv) | 72 | Decomposition, objective and penalty for one, three or seven edges |
| [Ordered products](records/product.csv) | 90 | Exact annular product rule and balanced tree, including odd lengths |
| [Distances](records/prefix.csv) | 363 | First group, root argument and scalar summation over depths |
| [Frequency filtering](records/freq.csv) | 84 | Finite frequency support and noncommutative power remainder |
| [Repeated emission](records/star.csv) | 36 | Abstract unitary in units of a full step |

[Checks](checks/verify.py) · [Spin orbits](checks/orbit.py) · [Gibbs transport](checks/gibbs.py) · [Utilities](checks/base.py)

The 731 finite cases check algebra, scaled quantities and small matrices. The three- and four-site cases use the transport differential equation with $h=0.64$, $J_0=1$ and $\beta=0.73$. The columns `high_remainder`, `power_error` and `leftover` measure actual nonlinear terms, which need not vanish. The comparison residuals are separate. These tests do not determine asymptotic constants.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with analysis, drafting, formalization and numerical verification.
