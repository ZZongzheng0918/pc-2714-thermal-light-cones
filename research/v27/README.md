# PC-2714 · A fixed perturbation of a signed energy current and a single spectral window

Zongzheng Zhang · Tsinghua University · Research note 27 · 20 December 2026

[Paper](output/pdf/pressure-shell-v27.pdf) · [中文证明导读](ProofGuide.md) · [TeX source](src/main.tex) · [Original partial submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)

**Partial analytical results.** The paper addresses Eq. (44) in [note 26](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/b74a30738d8f261c30ec3ef14033310fdc0aa349/research/v26/output/pdf/signed-work-v26.pdf). The model has a uniform nonzero transverse field and positive saturated couplings at exponent 5/2. A proof here is still missing even in this model. The registered problem also covers more general interactions.

## Results

* Theorems 3 and 4 compare the full log partition increment at a fixed strength with one normalized trace on a joint energy and momentum subspace. The extra register implements rounded Gibbs weights. Proposition 5 gives one high power and an equivalent tail test.
* Theorems 6 and 7 bound the pressure by a term of order $|\lambda|^{4/3}$ per site plus $O(|\lambda|/\sqrt r)$. Equation (23) bounds a sum of squared local second moments after subtracting a floor. Equation (24) covers spatially varying coefficients and permits independent choices of time at different cuts.
* Under the tensor approximation (28), Theorem 9 gives a sufficient test at energy resolution smaller than inverse evolution time. Theorem 10 is an alternative with entropy and arbitrary finite memory, without that hypothesis.
* Theorem 11 and (50) give quadratic estimates with the entropy retained. Under (28), the positive spectral fraction is at most $\exp(-c n a^2)$ for $a\ge C G^{-3}$ by (47). The desired estimate (17) has a linear exponent in $a$. Neither (28) nor this last improvement is proved.
* Section 9 constructs controlled exchanges with small low-order derivatives and a nonzero limiting pressure. Two modifications test the sharpness of the fourth-power and quadratic exponents under the indicated work inequalities. The examples use many-spin operations chosen separately at each cut. They give no counterexample to PC-2714.
* Theorem 13 bounds the rate of change of relative entropy after any quantum channel by the spectral width of a generator preserving the reference times the input divergence, up to a numerical constant. Theorem 14 turns the magnetic witness into a current test with fixed observables. Equation (59) requires a large coherence across at least one energy threshold. These two results use no tensor hypothesis.

## Reproduction

From this directory run the following commands as needed. The basic check uses Python, NumPy and SciPy. The TeX build also needs pdfLaTeX and the packages in the preamble.

```sh
python -I -B reproduce.py
python -I -B reproduce.py --tex
python -I -B reproduce.py --skip-numeric --challenge /path/to/Challenge.lean
python -I -B reproduce.py --skip-numeric --challenge /path/to/Challenge.lean --lean
```

The first command checks file hashes, the statement inventory and recorded axiom dependencies, then recomputes the tables. The last two commands are for authorized holders of the matching task. The third compares the locally assembled source to the compiler record. The fourth also invokes Lean 4.35.0 with Mathlib v4.35.0 on LEAN_PATH. In the repository the formal directory is shared. In the standalone archive it is included locally. The task and the assembled source are excluded.

The 24 new statements in Shell27 include a distance sum, an estimate for charging a larger interval to a smaller one, the finite summation under stated row and column bounds, and scalar pressure inequalities. There are 746 named auxiliary theorems in the combined record. The construction of the intervals, the quantum operator arguments and the registered theorem are outside the formal check.

| Data | Rows | Calculation |
| --- | ---: | --- |
| [shell.csv](records/shell.csv) | 288 | Periodic Ising Hamiltonians on 5–8 sites, momentum identity, rounded weights, direct pressure, high power and tail bound |
| [saddle.csv](records/saddle.csv) | 32 | Two overlapping cuts on five spins with memory dimension 2 or 3, fixed output fields, inner variational equality and memory pinching |
| [exchange.csv](records/exchange.csv) | 88 | Marker selection and analytical bounds on the derivative and forced-event probabilities |
| [packing.csv](records/packing.csv) | 40 | Interval selection on scalar arrays up to 32,769 sites, with every radius from r to r squared tested |
| [derivative.csv](records/derivative.csv) | 48 | Projection-orbit derivatives, inertia counts, convex tail inequality and a fixed reference on a rescaled narrow band |

The script uses one BLAS thread and a fixed random seed for the output fields. Last digits can vary with linear algebra libraries. The finite experiments do not establish asymptotic bounds. OpenAI Codex assisted the derivations, implementation and checks.
