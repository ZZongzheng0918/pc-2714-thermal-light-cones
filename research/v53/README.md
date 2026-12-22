# Separation of thermal arrivals and the signed current

Zongzheng Zhang · Tsinghua University · 22 December 2026

[Paper](output/pdf/velocity-v53.pdf) · [中文证明导读](ProofGuide.md) · [TeX source](src/main.tex) · [Previous note](../v52/README.md)

**Partial analytical result for PC-2714.** We consider the open Ising chain with all positive bonds exactly $J_0/r^{5/2}$ at fixed positive inverse temperature, coupling and uniform transverse field. The uniform estimate in [note 51](../v51/output/pdf/velocity-v51.pdf), equation (61), remains open. The registered problem covers more general interactions.

## What changes

1. **Two arrivals.** At a common time lag $|t|\le 4d^\theta$, Theorem 1 gives
   $$\left\|R_d^*U_t\sum_{D\ge16d} R_D z_D\right\|\le C d^{-\eta}\left(\sum_{D\ge16d}\|z_D\|^2\right)^{1/2}.$$
   This gains a power already for $D=16d$. Equation (31) of note 52 allows longer lags but retains a ratio term. The new estimate compares arrivals. A subsequent emission uses a different product.
2. **Testing the current.** Equation (13) takes a difference $E_d=N_{16d}-N_d$ between inverses sharing the entire large-width tail. Only the four widths $d,2d,4d,8d$ change in their defining sums. By changing the strength between bands and keeping the sender unchanged, (20) absorbs the matched term of the new decomposition into a uniform error. The budget $\sum E_d^2\le4I$ is per band. Equations (24) and (25) distinguish the measured minimum from the test on the unprojected one-site orbit.
3. **Two disjoint frequency windows.** Theorem 7 gives a test of the physical vector at a single common spectral scale. In (34) one can take the better of two signed estimates separately on every band. If the sum of the square roots of the direct transfer powers stays bounded, a divergent velocity requires both destructive interference outside the target window and positive signed response from mixing the inside and outside of that window on common bands. Equation (35) calculates the compensating cross term. Testing only a diagonal or an infinite-time limit would miss this possibility.
4. **Scope.** Section 10 constructs a continuous unitary example starting from one basis vector. The unweighted sum of emission powers stays bounded while the signed mean grows. The maps do not have the spatial grid structure of the physical chain. This example only tests a proposed inference from operator inequalities.

## Review and reproduction

The argument depends on earlier thermal estimates in [41](../v41), [47](../v47), the velocity and measurement reductions in [50](../v50) and [51](../v51), and the first variation and synthesis bounds in [52](../v52). Sections 2–4 detail the compression of a product and the sum over all larger source positions before the receiver is applied. Review should also check the common lag law within a band, the centered displacement and the two orientations in Section 9.

Run `python -I -B reproduce.py` in this folder with Python, NumPy and SciPy. The script checks 20 manifest entries and 24 recorded auxiliary results and recomputes 738 rows in [ten tables](records). Use `--lean` with Lean 4.35.0 and matching Mathlib on the search path to compile the [supplement](formal/Pair53.lean) again. The [log](formal/Pair53.lean.log) records the source hash and axiom dependencies. Use `--tex` with pdfLaTeX to rebuild in a separate directory. The distributed PDF was built with Tectonic.

The [spin tests](records/spins.csv) use one-site inputs and physical cuts on four and six sites. The [centered multiplier test](records/center.csv) uses the physical displacement on three and four sites and inserts an artificial skew-adjoint part to distinguish the two orientations. The [exterior tests](records/exterior.csv) use synthetic columns and projections to verify the signs and the finite identity including the far tail. Other tables cover grids, split and dressed Gibbs projections, the analytic strip, lag averages, noncommuting inverses, Fourier factors and the example.

Finite tests and auxiliary Lean statements do not certify the analytical inequalities. These still need independent review. We have no uniform bound on (34), no removal of the double-logarithmic loss and no completed formal proof of the registered theorem.
