# PC-2714 · Research note 22

**How far can a magnetic measurement lower the energy of a spin chain?**

Zongzheng Zhang · Tsinghua University

[Paper](output/pdf/energy-detectors-v22.pdf) · [中文证明导读](ProofGuide.md) · [Source](src/main.tex) · [Discussion](https://github.com/OpenRSI-Foundation/physics-commons/issues/935) · [Prior note](../v21/output/pdf/energy-exchange-v21.pdf)

This is **partial research** on the open chain with all bonds equal to $J/r^{5/2}$ and a fixed uniform transverse field $0<h\le J$. The main registered theorem covers a larger class. The argument here still needs a propagation estimate even in this model.

## Results and their limits

| Location | What is established |
| --- | --- |
| Theorems 1 and 2, pp. 2–4 | For a prescribed amplitude error, a formula in prefix singular values gives the optimal guaranteed energy decrease. One partial isometry works on the entire receiving interval. |
| Theorem 4 and Proposition 5, pp. 6–8 | A signed magnetic second moment is bounded by energy above the minimum or by relative entropy. The bounds extend to the filtered force uniformly in frequency. |
| Lemma 6 and Section 7, pp. 8–11 | A sequence of swaps between two copies controls intermediate counts. A single test with $R^2/d\ge C\log(2+d)$ admits a drop proportional to $R^2/d$. |
| Theorems 7 and 8, pp. 12–16 | A thermal comparison for long downward products, absolute estimates for mixed orders, and a tail bound for the true receiver. |
| Proposition 9 and Theorem 10, pp. 16–18 | Bounded detectors for long powers and a constraint on a return through the actual unitary. A large signal requires sender energy loss or a large number of orthogonal sender directions after the intervention. |
| Theorem 11 and Lemma 12, pp. 19–24 | Even a single exact highest eigenvector of one parity has a macroscopic near-zero response, including at $h=J$. The effect persists on the sender for a growing interval of coupled real time. |
| Section 13, pp. 24–25 | The infrared integral used in the proof has a rational upper certificate below 1.19. |
| Section 14, pp. 25–27 | Equations (46)–(48) specify remaining sufficient conditions, including the one-sided signed route. |

The counterexample concerns a bound on arbitrary energy-window states. It is consistent with a thermal light cone. Equation (33) suppresses the remote response for short times or sufficiently large distances. For a linear time and distance the incoming cost in (32) can still dominate the negative term in (33). The factor $1+|\log\eta|$ in the mixed-word estimate is separate from the logarithmic loss in the propagation window.

## Reproducing the bundle

Use Python with NumPy and SciPy. In the extracted directory run

```text
python -I -B reproduce.py
python -I -B reproduce.py --tex
python -I -B reproduce.py --challenge /path/to/Challenge.lean --lean
```

The first command checks the manifest, the recorded axiom list, finite regression cases and every parameter tuple in the stored tables. The second also rebuilds the paper with pdfLaTeX in a temporary directory. The third requires the authorized local task file, Lean 4.35.0 and a matching Mathlib environment on LEAN_PATH. The package excludes task sources, generated combined inputs and credentials. The stored transcript checks 624 auxiliary declarations, 19 added in this note. The arguments about operator inequalities, dynamics, order in the open chain and limits are analytic proofs in the paper. No checker success is claimed for the registered light-cone theorem.

To regenerate the five main tables use fresh file names. The largest dense diagonalizations require substantial time and RAM. The quick checks do not recompute the entire large grid.

```text
python -I -B checks/edge.py new-edge.csv
python -I -B checks/pressure.py new-pressure.csv
python -I -B checks/flag.py new-flag.csv
python -I -B checks/trajectory.py new-physical.csv 8 13
python -I -B checks/echo.py new-echo.csv 8 14
```

| File in records | Rows | Interpretation |
| --- | ---: | --- |
| edge.csv | 96 | Top gap, longitudinal and transverse responses, and the energy-weighted sum rule. |
| pressure.csv | 216 | Boundary pressure correction, ground coercivity and filtered Gibbs moments. |
| flag.csv | 810 | Numerical optimal decrease, missed amplitude and dual lower bound for a larger decrease. |
| physical.csv | 33,696 | Amplitudes on a seven-site bath after optimization for four-site alignment. The second schedule inserts a pulse and reverses the direction of time. |
| echo.csv | 945 | Independent optimization for six-site alignment followed by a norm-one detector and the true inverse rotation. Energy changes use the incoming bin midpoint. |

Only the rational part of `checks/edge.py` certifies the quadrature bound. No floating point diagnostic is used to infer a uniform constant. The 96 random cases in `checks/flag.py` also use complex projections and repeated energies. The separate `checks/mixed.py` checks the order of the tilted factors on 1,008 words, the trial-state inequalities on 171 parameter choices and 27 two-copy swap steps. The remaining Python files supply shared linear algebra and previously used finite checks.

## Attribution

OpenAI Codex assisted with research, drafting, numerical experiments and auxiliary Lean proofs. The paper cites the sources used for reflection positivity and the nearest-neighbor comparison. The preceding research notes document dependencies of the propagation criteria. This bundle is intended for independent review.
