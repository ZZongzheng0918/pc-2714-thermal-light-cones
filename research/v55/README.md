# Ordered currents on a thermal spin chain

Zongzheng Zhang · Tsinghua University · 22 December 2026

[Paper](output/pdf/velocity-v55.pdf) · [中文证明导读](ProofGuide.md) · [TeX source](src/main.tex) · [Previous note](../v54/README.md)

**Partial analytical result for PC-2714.** We work at exponent $5/2$ with couplings exactly $J_0/r^{5/2}$ and fixed $J_0,h,\beta>0$ in the transverse-field Ising chain. The linear window remains open, including for this model. The registered problem has more general interactions.

## If a linear window fails

Write $T$ for the observation time, $n$ for a length comparable to the separation, and $v=n/T\to\infty$. The new observable compares two spatially ordered lists of Gibbs cuts on the same one-site orbit. It is antisymmetric in the two observation times.

* **One orbit.** Theorems 2 and 3 connect the signed correlation to a common average of displacements over blocks. At each admissible integer duration the block test retains a fixed positive lower bound for the projected mass at both endpoints. This conclusion is for a weighted integral over starts.
* **Three exclusions.** Theorem 4 removes both zero-transfer strips and the equal-input strip at a fixed resolution $\delta/T$ in the mixed test. Their total Fourier norm cost before conversion to currents is $O(\delta)$. The test differs from the single-list power matrix in note 54.
* **Two times.** Theorem 8 retains order $v^2$ after deleting up to $c v^2$ widths separately on each side. The short-lag contribution tends to zero. Theorem 9 separates the frequency tail from the remaining power test. Equation (32) controls the direct contribution using a logarithmic spectral moment.
* **Many spatial groups.** Theorem 10 uses $q=\lfloor n^{1/10}\rfloor$ groups of four interlaced lists. At least $q/2$ singular values of (35) must be at least $c v^2/q$. The transfers have the same sign and a relative mismatch at most $C M^{\varepsilon/2}/q$, with $M=1+\log(2+1+\log(\mathrm e+n))$. Corollary 11 expresses this condition through the common time integral (42).

The best approximation of (42) by matrices of rank at most $\lfloor q/4\rfloor$ must therefore leave trace norm at least $c'v^2$. A uniform upper bound on this remainder would rule out the proposed failure sequence. This upper bound is open. The analytical inputs from earlier notes and the new arguments need independent review.

## Reproduction

Run `python reproduce.py` here with NumPy and SciPy. The script checks 27 file hashes, audits 37 auxiliary Lean results and reruns 1,764 finite cases in [17 tables](records). Use `--lean` with Lean 4.35.0 and a matching Mathlib search path to recompile the [supplement](formal/Pair55.lean) and audit its dependencies. The [record](formal/Pair55.lean.log) includes the source hash. The distributed PDF uses Tectonic. The optional `--tex` switch uses pdfLaTeX.

The [physical test](records/physical.csv) uses the full Liouvillian basis on three and four sites. [Spatial order](records/spatial.csv), [block displacement](records/block.csv) and [time lags](records/lags.csv) use finite Gibbs cuts. The [interlacing](records/interlace.csv), [crossing](records/crossing.csv) and [nuclear norm](records/nuclear.csv) tests use constructed matrices or trajectories. The spline in the frequency tests and Gaussian in the time quadrature test check finite identities only. Their regularity and support are not assumptions in the analytic proofs. The [common-time check](records/common.csv) tests the phase sign, reciprocal expansion and finite scalar errors. The Lean file verifies algebraic and scalar steps. Neither these calculations nor Lean verify the chain-length-uniform estimates or the full registered theorem.
