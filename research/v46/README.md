# Two endpoint tests for a thermal displacement

Zongzheng Zhang · Tsinghua University · 22 December 2026 · PC-2714 research note 46

[Paper](output/pdf/joint-v46.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex) · [Lean supplement](formal/Pair46.lean) · [Compilation record](formal/Pair46.lean.log)

**Partial analytical result.** Work on the one-dimensional open Ising chain with all bonds $J_0 |i-j|^{-5/2}$, $J_0>0$, a fixed uniform field $h>0$ and fixed $\beta>0$. Section 4 records the estimates inherited from earlier analytical notes. Those estimates and their use here require independent review.

## What has changed

Equation (40) of note 45 replaces a vector testing each oriented output. An incoming component can have a large magnetic response. Here a single test asks whether that component can be synthesized from magnetic observations both before and after the same step.

* Equation (9) measures the least squared coefficient norm plus a penalty for reconstruction errors. The two coefficient vectors are independent. The targets are $X$ and $UX$ for the specified evolution $U$.
* Theorem 1 controls both sides of the spatially tapered current on vectors of bounded reconstruction cost, uniformly at fixed threshold and width $T$. Equations (10) and (12) transfer this to mixed matrix elements of the original current against a thermal test. Equation (41) also bounds the coherent incoming jump sum under the reconstruction hypothesis.
* The signed Gram identity (30) retains the difference between two reconstructions. A bound on the kernel with a squared spatial difference gives (32). Sections 5 and 9 account for the failure of the Gibbs projections to nest.
* Theorem 5 projects once at the initial time and evolves that vector over every edge. Proposition 6 allows time shifts in the observations. Theorem 7 uses one trajectory for an entire family of such tests and controls the root mean square of the errors over the edges, equations (45)–(47).

## Limits of the result

The scale condition (2) and the positive threshold and finite spatial support in (6)–(8) matter. The penalty in (9) uses $\epsilon=T/G$ with $G=\lceil(e+T+\Lambda)^{100}\rceil$. Bounded cost requires very accurate reconstructions. The joint score is different from the individual detector norms. The example in Section 14 shows why a high response at every time does not suffice by itself. It is an abstract two-level rotation outside the spin-chain hypotheses.

The retained orbit can still have a large signed mean. Its initial vector need not be a one-site input or satisfy the thermal bound. The equilibrium spectral overlap criterion remains available for separate investigation. The double logarithm, the general interactions, and the registered Lean statement remain open.

## Reproduce

Run this command here with Python, NumPy and SciPy.

```sh
python -I -B reproduce.py
```

It checks all 18 file hashes, audits the recorded names, source digest and axiom dependencies, then recomputes the six data tables. Add `--lean` for a fresh check with Lean 4.35.0 and Mathlib v4.35.0 on the search path. Use `--tex` to rebuild the paper with pdfLaTeX under `tmp/rebuild`, or `--skip-numeric` to skip the tables. No task download is needed.

| Table | Cases | Finite check |
|---|---:|---|
| [Tents](records/spline.csv) | 156 | Spatial window kernel and second differences |
| [Ramps](records/ramp.csv) | 360 | Integer counts over translated grids, including clipped edges |
| [Gram matrices](records/gram.csv) | 200 | Exact and perturbed pairs of complex reconstructions |
| [Thermal orbits](records/physical.csv) | 216 | Three and four spins, both time signs, one to five steps and joint projections |
| [Common trajectory](records/common.csv) | 192 | Three simultaneous schedules with one involving time shifts, using 64 spin and 128 synthetic cases |
| [Rotation](records/pulse.csv) | 32 | Two-level check of the difference between response and reconstruction |

[Spin algebra](checks/base.py) · [Gibbs transport](checks/gibbs.py) · [Window tests](checks/window.py) · [Orbit checks](checks/trajectory.py) · [Convex optimization](checks/common.py)

The common-trajectory script minimizes the finite dual over three nonnegative multipliers, checks stationarity, feasibility and complementarity, and compares the stacked error against the finite operator bound. The 1156 cases test proof ingredients with small window widths. They do not simulate the asymptotic scale regime. The 18 Lean statements check auxiliary algebra, including the finite sum identity and scalar reconstruction bound. They leave the thermal and operator estimates to analytical review.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with analysis, drafting, formalization and numerical verification.
