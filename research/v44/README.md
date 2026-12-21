# Ordered returns of a magnetic response

PC-2714 · Research note 44 · Zongzheng Zhang, Tsinghua University

[Paper](output/pdf/return-v44.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex) · [Finite records](records)

**Partial analytical result.** The model has positive Ising bonds $J_0 r^{-5/2}$ and a fixed uniform transverse field $h>0$. This note uses the single-site orbit throughout the time average in [note 43, equation (19)](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/dd4c477d2970e8ecbc5cdba935c4e7bb75bac3ab/research/v43/output/pdf/overlap-v43.pdf). The linear propagation bound remains open even for this model. The arguments, including inputs from earlier notes, need independent review.

## What changes on the physical orbit

The left and right spin means enter the same signed operator in (7). Near zero frequency their common part has coefficient $O(1/T)$. We apply a cutoff to the signed combination before frequency averaging. The earlier global-conjugation example concerned a single snapshot. Here a failure must support repeated observations separated by evolution with the given Hamiltonian. Lemma 3 also uses the initial site's distance from the tested cuts. Several of the intermediate estimates extend to larger input classes.

* **Theorem 5** controls all position pairs at once. At lags from $dJ^6$ to $dJ^{P+10}$ the part of the transfer matrix beyond speed $J^\eta$ has operator norm at most $C\exp(-c\sqrt d)$. The matrix links the retained magnetic responses. Here $J$ is comparable to $\log d$, and $P$ and $\eta>0$ are fixed.
* **Theorems 1 and 9** keep complex amplitudes. Failure forces a return at some high order with both endpoints on the same orbit. The real part is taken after integration and summation. The full-duration version permits a vanishing fraction of unrestricted long gaps. Its lower bound applies to the root of the amplitude.
* **Theorem 10** keeps every sampled squared response. These numbers have an exact representation as one-time marginals of nonnegative chain weights of bounded total mass. All separations have a speed restriction. The long-time bound includes a double logarithm of the number of cuts. The proof uses a current estimate with a different time at each cut in Lemma 11. No measured quantum trajectories are assigned to the chains.
* **Equations (31)–(33)** restrict both the two-spectrum overlap and the weak-field central mass test to frequencies passing a dynamical test. The same data can be required to pass (35) too. The restricted set could still contain all relevant peaks.

The remaining obstruction includes small persistent responses on many slow or stationary branches. The chain decomposition does not determine their coherent products. A quantitative exclusion of those returns or an adequate bound on their spectral weight is missing.

## Reproduction

Run `python -I -B reproduce.py` here with Python, NumPy and SciPy. The command verifies the manifest, audits the Lean log and repeats the finite checks. Add `--tex` to rebuild the paper with pdfLaTeX. Supply `--challenge PATH_TO_CHALLENGE` for an authorized local challenge file to reconstruct the formal source. Add `--lean` to compile it with Lean 4.35.0 and matching Mathlib. The repository shares the formal sources across notes. The standalone archive includes them.

| Table | Cases | Check |
|---|---:|---|
| [Thermal](records/thermal.csv) | 60 | Gibbs transport, adjoint, prefix range and quadrature |
| [Physical](records/physical.csv) | 32 | Two-time returns on four and five spins |
| [Products](records/products.csv) | 48 | Direct enumeration of ordered products with step restrictions |
| [Resolvent](records/resolvent.csv) | 108 | Disk estimate for finite matrices |
| [Scalar](records/scalar.csv) | 240 | Normalized simplex integrals |
| [Shells](records/shells.csv) | 36 | Distant row bounds |
| [Masks](records/masks.csv) | 54 | Time and position restrictions |
| [Restricted](records/restricted.csv) | 120 | Gaussian convolution on selected frequencies |
| [Horizon](records/horizon.csv) | 216 | Full-interval counting and error budget with a prescribed small tail |
| [Paths](records/paths.csv) | 96 | Exhaustive antichains and independent linear programs for real spin-chain data |
| [Graph](records/graph.csv) | 72 | Noncommuting synthetic projections, shifted times and ordered reconstruction |

[Spin routines](checks/base.py) · [Detector and chain checks](checks/detectors.py) · [Ordered products](checks/ordered.py) · [Array and spectral tests](checks/shells.py)

The 1082 cases test finite identities and estimates. They do not prove the asymptotic assertions. The 17 new statements in `Return44.lean.inc` bring the supplement to 1182 auxiliary theorems. The analytical results and the registered claim have no complete formal proof.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with analysis, drafting, formalization and numerical verification.
