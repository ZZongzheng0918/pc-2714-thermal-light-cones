# Persistent currents on a single tree of thermal cuts

Zongzheng Zhang · Tsinghua University · 23 December 2026

[Paper, 17 pages](output/pdf/velocity-v62.pdf) · [中文导读](ProofGuide.md) · [Source](src/main.tex) · [Lean](formal/Pair62.lean) · [Tables](records)

**Partial result for PC-2714.** The model is the homogeneous transverse-field Ising chain with all couplings $J_0 |i-j|^{-5/2}$ and $h,J_0,\beta>0$ fixed. The proof uses estimates in earlier research notes, including [note 41](../v41), [note 42](../v42), [note 52](../v52), [note 60](../v60) and [note 61](../v61). Independent mathematical review is needed. The unrestricted endpoint and the registered Lean theorem remain open.

## Main claims

Suppose a fixed thermal signal crossed distances comparable to $n$ in time $T$ with $v=n/T$ tending to infinity.

* **Theorem 1.** In [note 61](../v61), the grid, labels and widths could change with time, and a label could occur on either side. Here one translated grid, one offset and the same sending intervals work throughout an interval of length at least $2^{c v^2}$. At least $\exp(c_1 2^{c_2 v^2})$ labels each have at least $c_3v^2$ nested sends with disjoint targets. Their currents satisfy (17) on the same one-site orbit. Which smaller cells within a target realize (18) can still vary.
* **Sections 6–8.** Each selected label uses one terminal state of the binary projection tree at the center time. Its relative entropy densities on disjoint shells to the left have sum at least $c v^2$. The entropy estimate continues to hold when this conditional state evolves freely. This continuation is distinct from the unmeasured trajectory on which the signs are tested.
* **Proposition 6.** The grouped spectrum controls how many smaller widths may first be discarded. If the bulk overlap tends to zero, the cutoff exponent can grow faster than $v^2$. No spectral decay is assumed in Theorem 1.
* **Theorem 7.** The same outcome has large energy even after taking the difference of the two multiplication sides in (27). This difference annihilates the Gibbs vector exactly. Equation (31) gives the cancellation under time averaging. Equation (32) allows the same labels to satisfy both tests.
* **Corollary 8.** Under the time, grid and leaf sampling in Section 11, the probability of the repeated pattern is at least $c v^2/(1+\log(2+\Lambda))$, where $\Lambda=1+\log(e+n)$. The expected shell sum restricted to these outcomes is at least $c'v^2$. Individual label masses can be extremely small.
* **Section 12.** A real auxiliary Hamiltonian on a line with internal states tests the limitation of an argument using orthogonality and an exact position derivative alone. It does not have the physical interaction or the input of PC-2714.

The allocation in (23) distributes the signed current of a whole row after checking its sign. No individual leaf amplitude is claimed to have that sign. A sufficient remaining estimate is stated on page 17.

## Reproduction

Run without Python optimization, using Python 3 with NumPy. The first command audits the supplied digests, the recorded proof dependencies and the 509 rows in nine tables.

~~~text
python -I -B reproduce.py
python -I -B reproduce.py --skip-numeric --lean
python -I -B reproduce.py --skip-numeric --tex
~~~

Fresh Lean compilation needs Lean 4.35.0 and its matching Mathlib on the search path. The [29 auxiliary statements](formal/Pair62.lean) include the finite removal bound, simultaneous selection, the quadratic count, the tail probability and restricted expectation, and algebra for the two multiplication sides. The [compilation record](formal/Pair62.lean.log) reports their dependencies. These statements assume the relevant analytic inequalities. They do not certify the full proof. The optional TeX command uses pdfLaTeX. Tectonic produced the distributed PDF, so file bytes may differ.

| Table | Scope |
| --- | --- |
| tree | Four-spin Gibbs transport and translated binary tests. Checks probabilities and split identities. The difference from a single cut difference need not be zero. |
| modular | Thermal annihilation and the commutator identity on a four-spin chain. |
| cancellation | Three-spin sender and receiver spectra. The independently computed formula for the difference and its Gaussian bound are tested. |
| relative | Four-spin marginal, mutual information and conditional relative entropy identity. |
| selection, spatial | Synthetic finite allocations, nested grids and disjoint targets. |
| persistence, shells | Periodic convolution with independent radii and the two dyadic kernel sums. |
| toy | Direct unitary evolution by a truncated exponential series in the auxiliary model. Compares position derivative and current. |

These finite diagnostics do not realize a failure sequence or prove thermodynamic estimates.
