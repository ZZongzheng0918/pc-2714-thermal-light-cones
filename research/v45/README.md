# Magnetic response of a signed displacement

Zongzheng Zhang · Tsinghua University · 21 December 2026 · PC-2714 research note 45

[Paper](output/pdf/current-v45.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex) · [Lean supplement](formal/Outgoing45.lean) · [Compilation record](formal/Outgoing45.lean.log)

**Partial analytical result.** Consider a finite open Ising chain with every bond $J_0 |i-j|^{-5/2}$, $J_0>0$, a fixed uniform transverse field $h>0$ and fixed inverse temperature $\beta>0$. The constants can depend on these parameters. The targeted linear propagation bound remains open, including in this model. The registered Lean theorem is unproved.

## What the paper shows

* Equation (6) writes the signed displacement per unit time as a bounded adjacent term and two sums of long jumps. Both present the spatially higher endpoint as the output. One uses inverse time evolution and a minus sign.
* Theorem 2 bounds the magnetic response of each **sum** at the output, even with independent phases on the summands as explained in Section 11. For time step $T$, width $d$ and distance $N>d$ the bound is $C_q[(T/d)^{1/q}+N/T]$ for each fixed integer $q\ge4$. This includes full signed spin differences and one-sided means. Here $T^{127/128}\le d\le T$ and equation (3) imposes a lower bound on $T$ in terms of the number of cuts. In particular the response at $d=T$ and $N\le2T$ is uniformly bounded.
* Theorem 8 uses one spectral projection for a chosen family of measurements. Theorem 10 uses the nearest point in a convex set for **all** the allowed measurements at once. Even the sum of absolute errors in testing the oriented jumps costs at most $C_q/\rho$ at threshold $\rho$. For a hypothetical divergent speed $v$, choosing $\rho=v^{-1+\eta/4}$ gives error $o(v)$ and aggregate root response $O(v^{-1+\eta})$ over the widths in Section 10. The supremum in (37) is inside both sums.
* Corollary 11 uses the same two retained vectors evolved by the original Hamiltonian for all time shifts up to $T/[\sqrt{L_T}(1+\log L_T)]$ in absolute value, where $L_T=1+\log(e+T)$. The shifted measurement in (38) moves the cut projections as well as the spin multiplier.

The retained vectors only test the outputs. They need not come from a one-site preparation, and one need not be the time-$T$ evolution of the other. Equation (40) still permits an input with large magnetic response to couple to a test vector with small response. A uniform upper bound for the signed average in (23) is missing. The double-logarithmic loss persists. The paper uses estimates from earlier analytical notes listed in Section 4 and the references. Independent review of those inputs and their use here is needed.

## Reproduction

Run the following in this directory with Python, NumPy and SciPy. The calculation uses one BLAS thread.

```sh
python -I -B reproduce.py
```

The default checks the SHA-256 manifest, the recorded Lean names, source hash and axiom lists, then recomputes six tables and compares their entries with the saved data. Use `--skip-numeric` to skip the tables. Add `--lean` to compile the standalone source with Lean 4.35.0 and Mathlib v4.35.0 available on the search path. Add `--tex` to rebuild the paper with pdfLaTeX in `tmp/rebuild`. The supplement imports Mathlib directly. No private task file is needed.

| Data | Cases | Scope |
|---|---:|---|
| [Splines](records/spline.csv) | 238 | Exact target matrix of signed distance weights, computed in floating point |
| [Physical motion](records/physical.csv) | 144 | Full Gibbs transport, one-site preparation, both time signs, four to six spins |
| [Spectral split](records/spectral.csv) | 192 | Singular values and the retained test on four or five spins |
| [Exponents](records/exponents.csv) | 300 | Power margins and their base-two logarithms in (17) and the scale sum |
| [Joint measurement](records/joint.csv) | 40 | Finite threshold, common band and central difference on four spins |
| [Convex projection](records/polar.csv) | 128 | Phase alignment, normal equation and projection bound, including two extra time shifts in 48 physical cases |

[Spin matrices](checks/base.py) · [Gibbs transport](checks/gibbs.py) · [Signed displacement](checks/current.py) · [Joint measurements](checks/joint.py) · [Convex projection](checks/polar.py)

The polar tests prescribe an active constraint and scale additional constraints to be slack. The shifted tests evaluate two pullbacks of a single residual. The synthetic examples use complex random matrices. The 1042 finite cases test identities and proof ingredients at small sizes. The time and size restrictions of the asymptotic results are outside the reach of the small chains. The 18 auxiliary Lean theorems include alignment of a finite complex sum. They do not formalize the analytic estimates or the registered problem.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with analysis, drafting, formalization and numerical verification.
