# Thermal light cones from a grouped magnetic spectrum

Zongzheng Zhang · Tsinghua University · 23 December 2026

[Paper, 21 pages](output/pdf/velocity-v61.pdf) · [中文证明导读](ProofGuide.md) · [TeX](src/main.tex) · [Lean](formal/Pair61.lean) · [Checks](records)

**Partial research result for PC-2714.** The paper concerns the homogeneous qubit chain with positive bonds $J_0 |i-j|^{-5/2}$, fixed nonzero uniform transverse field and fixed positive inverse temperature. It relies on earlier analytical estimates linked in the paper. Independent mathematical review is needed. This supplement leaves the registered theorem open.

## What is new

* **Theorem 1 and Corollary 5.** The widths are summed in square within groups that grow very rapidly. Write $K(T)$ for the magnetic overlap in (3). For numerical profiles comparable to $1/[\log T(\log\log T)^p]$, the grouped test converges exactly for $p>1$. The earlier sum in [note 43](../v43) required $p>2$. Establishing such an envelope for the physical chain remains a separate problem.
* **Theorems 6 and 7.** Only high-mass frequency bins, strong magnetic multipliers and small projected source weights on the same orbit are needed in the positive estimate. Summability of $J K(T_J)$ alone excludes the divergent minimum powers in [note 60](../v60). The grouped test also controls the remote scalar products. The bound on the raw power for an arbitrary common smoothing radius remains distinct.
* **Theorems 8 and 9.** For a wider class of globally rotated spins, a converse holds even for the positive observation of the actual filtered jump vectors after grid averaging and subtraction. It concerns a fixed time horizon, a specified width restriction and uniform bounds on the generator and imaginary-time shifts. It gives no lower bound on a signed current along the true one-site trajectory.
* **Theorem 10.** Without a spectral decay hypothesis, a hypothetical sequence with $v=n/T$ tending to infinity forces simultaneous positive currents for at least $c_0 v^2$ widths at each time throughout an interval of length at least $2^{c v^2}$. At each such time, on one translated grid, at least $\exp(c_1 2^{c_2 v^2})$ distinct cut labels participate in nested sources or nested receiving cells, each at $c_3 v$ or more widths. This is a necessary condition. The labels and grid may change with time. The estimate uses a single finite dominating measure (43) for nonnested cut projections, with explicit signed thresholds (46) and magnetic restrictions (48)–(49).

The counts in Theorem 10 alone are consistent with arbitrarily slow divergence of $v$. The unsolved issue is how long unitary evolution from a single spin can support this signed pattern. There is no claim of an unconditional linear window here.

## Reproduction

Use a Python 3 environment with NumPy and SciPy. Run from this directory without Python optimization.

~~~text
python -I -B reproduce.py
python -I -B reproduce.py --skip-numeric --lean
python -I -B reproduce.py --skip-numeric --tex
~~~

The first command verifies SHA-256 digests, audits the recorded Lean output and recomputes 707 rows in 14 tables with floating-point tolerances. The second requires Lean 4.35.0 with the matching Mathlib on the search path. It recompiles the 46 auxiliary results including the finite packing construction under an explicit bound on disjoint collections. The [log](formal/Pair61.lean.log) lists their dependencies. No registered problem checker is run by these commands. The third command uses pdfLaTeX under a temporary build directory. The distributed PDF was built with Tectonic. PDF bytes may depend on the engine, fonts and build time.

## What the checks cover

| Tables | Interpretation |
| --- | --- |
| shifted, cells, packing | Four-spin transported projections. Check the time shift, adjacent Gram identity and interval recursion against exhaustive enumeration. |
| senders | Four-spin sender with a prescribed external distance profile and test frequencies. |
| gridcore, allocation | Count the overlap of the two target intervals for every translation on finite grids. Test signed row selection and the exact allocation identity on synthetic masses and phases. |
| persistence, independent, minimum | Periodic finite convolution with different radii, vector grouping and constrained minimum-power diagnostics. |
| grouping, budget, masses, sampling, balance | Scalar summability and thresholds, tail integration, spectral sampling and a model measure with detailed balance. |

The tables check specific identities and inequalities. They neither simulate a failure sequence nor establish a bulk spectral law. The Lean supplement does not formalize the many-body estimates or Theorem 10 in full.
