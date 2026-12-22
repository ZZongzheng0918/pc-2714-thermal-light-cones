# One-sided entropy transport in thermal spin chains

Research note 57 · Zongzheng Zhang · Tsinghua University · 22 December 2026

[Paper](output/pdf/velocity-v57.pdf) · [中文证明导读](ProofGuide.md) · [TeX source](src/main.tex) · [Finite checks](records) · [Lean supplement](formal/Pair57.lean)

This is a partial analytical result for PC-2714. The registered linear window remains open. The paper uses prior notes as analytical inputs. Its bibliography links to the versions available before this update.

## Main statements

* Theorem 1 improves the logarithmic divisor from note 15 for every fixed $2<\alpha<5/2$. For instance, $7/40$ is admissible at $9/4$ in place of $3/16$. The threshold $5/29$ is strict.
* Theorem 2 transports the one-sided relative entropy with bounded additive cost when the advance is at least $C_a T^{1+a}$, for **each fixed** $a>0$ at $\alpha=5/2$. The coefficient on the incoming divergence is $1+O_a(T^{-\delta_a})$. Constants may deteriorate as $a$ decreases.
* Theorem 8 uses this to lengthen the simultaneous lag tests from note 56 for the saturated Ising model. For large dyadic width $d$, the new grid reaches lags of at least $\exp(c d/(1+\log(2+d))^{14})$. The estimate concerns a necessary condition on a hypothetical failure sequence.
* Proposition 9 uses the true tracial projections on a stationary nonlocal observable. Every scale can pass those tests while all currents vanish. The example is outside the single-site evolution hypothesis. Summability of (34) on the specified physical histories is open.

The critical estimate of note 36 for the commutator retains an arbitrarily small **fixed positive** power of a double logarithm. Theorem 2 controls a different quantity and does not remove that power.

## Reproduction

Use Python with NumPy. From this directory run `python -I -B reproduce.py`. It checks the manifest, the Lean source hash, all recorded dependency lines and the seven finite tables. The optional flag `--lean` invokes Lean 4.35.0 with Mathlib on the search path. The optional flag `--tex` invokes pdfLaTeX three times in a working directory. The supplied PDF was built with an offline Tectonic installation. No byte identity between different TeX engines is expected.

The [Lean log](formal/Pair57.lean.log) covers 37 auxiliary scalar statements. These include the mesh inequalities, strip and disk algebra, induction margins, layer powers and the two sample exponents. The dynamical arguments, concentration, analytic interpolation, propagation induction and the example are mathematical arguments in the paper. No registered Lean acceptance is claimed.

| Table | Rows | What was tested |
|---|---:|---|
| exponents | 1,497 | Rational parameter and mesh inequalities at 499 values of $u$ with three choices of $q$ |
| delays | 71 | Exact rational layer constraints, using both ends for affine expressions |
| lag_grid | 388 | Size and entropy charge of the additional grid in logarithmic coordinates |
| orbit | 324 | Two reshaped derivatives, the pulled-back log vector and the modular phase estimate on noncommuting systems of three to five spins |
| insertion | 216 | Entropy of a finite phase mixture, positive domination and extraction at insertion |
| marker | 169 | Exhaustive tracial projection and suffix tests on small block examples, including two with fewer blocks than the asymptotic construction |
| marker_scales | 93 | Scalar large-width margins for the marker example, evaluated in log space |

The 2,758 rows are finite checks. Neither small systems nor scalar samples certify the uniform asymptotics. The tests of phase mixtures use a discrete distribution to check the insertion argument. They do not implement the full smooth filter of the paper. The records are numerical and use tolerances for floating-point comparisons.
