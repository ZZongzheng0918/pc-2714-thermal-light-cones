# PC-2714 · Thermal localization by clipping magnetic tails

Zongzheng Zhang · Tsinghua University · Research note 30 · 20 December 2026

[Paper](output/pdf/magnetic-localization-v30.pdf) · [中文证明导读](ProofGuide.md) · [Source](src/main.tex) · [Finite checks](checks/verify.py) · [Partial submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)

**Partial analytical result.** In the finite open chain with fixed $h,J,\beta>0$, every Ising coupling $J/|i-j|^{5/2}$ and a uniform transverse field $h$, Theorem 1 gives polynomial decay of the symmetric Gibbs-weighted single-site commutator up to

$$
 |t|\le \frac{cr}{(1+\log\log(e+r))^\kappa},
 \qquad \kappa>\frac{3(\sqrt{17}-1)}{5+3\sqrt{17}}\approx0.539418.
$$

In particular $\kappa=0.54$ is allowed. This improves the $3/5$ threshold of [note 29](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/c795ea8bb44a37bbe9636f14b59897ccdb4d30ef/research/v29/output/pdf/filtered-transport-v29.pdf). The physical estimate does not require a tensor hypothesis. The threshold itself, a fixed propagation speed and the general registered theorem are open.

## What changed

1. Proposition 2 localizes the relative rotation on a specified class of inputs. The magnetic scales cross over in (19). The comparison in (17) runs Duhamel on the original dynamics. Proposition 4 needs the same approximation on the input and on a boundary perturbation of it.
2. Equation (22) combines the directions of (45) and (49) of note 29. Theorem 5 controls the joint complex pairing through one phase decomposition. The three-spin example in (52) shows why destructive interference cannot be assumed for the vector cross term. Proposition 6 extends the sign test to the product of the two real entropy derivatives averaged over the auxiliary rotation duration.
3. Equations (40)–(42) close the derivative on the true path. The transport threshold is $(\sqrt{17}-1)/8$. Section 9 updates the speed-dependent powers in the operator induction.
4. Section 10 keeps the compact near-zero-frequency test and the two energy counts. The positive count (51) still needs the tensor approximation of note 28. The target linear positive rate and a sharp pointwise coherence bound remain open.

## Reproduction

Run `python -I -B reproduce.py` in this directory with Python, NumPy and SciPy. Add `--tex` for a local build with pdfLaTeX. With authorized local access, `--challenge PATH` assembles the verification input and compares it with the recorded digest. Adding `--lean` invokes Lean 4.35.0 with Mathlib v4.35.0 on LEAN_PATH. The repository uses the shared formal directory. The standalone archive contains its own copy. Both exclude the restricted task and assembled Lean input.

| Table | Rows | Test |
| --- | ---: | --- |
| [rectangles](records/rectangles.csv) | 84 | All spin patterns on the listed sizes through 16 sites, unique pair placement, clipping events and shell velocities |
| [boundary](records/boundary.csv) | 72 | Residual and energy terms on a thermal purification, centered differences and a finite Duhamel bound |
| [joint](records/joint.csv) | 96 | Joint direction, interference, Taylor error and discrete common phase matrices |
| [powers](records/powers.csv) | 26 | Strict iterations and margins, computed with rational arithmetic before rounding the output |

Separately, the two-cut test of (53) uses 12 endpoint inputs with a smooth compact autocorrelation and checks 96 directional derivatives by centered differences. The code also verifies 501 interpolation identities by integer arithmetic. The tests use deliberately small clipping levels to exercise clipping in small systems. The joint test uses a Gaussian for the Taylor expansion and a cyclic register for the decomposition identity. They do not establish the asymptotic estimates.

The 24 additions in Clip30 bring the combined Lean audit to 820 named auxiliary statements. The operator bounds, entropy estimates and history induction require independent mathematical review. The registered theorem is not verified. OpenAI Codex assisted with derivations, implementation and checks.
