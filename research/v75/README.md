# PC-2714 · Thermal records and earlier cut positions

Research note 75 · Zongzheng Zhang, Tsinghua University

[Paper](output/pdf/velocity-v75.pdf) · [Source](src/main.tex) · [中文导读](ProofGuide.md) · [Assumptions and checks](Audit.md) · [Previous public note](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/94d16abdb31a2eb1bc905b6c859202187b3370e7/research/v74)

The registered endpoint remains open. This is a conditional obstruction to fast propagation for the fully saturated, uniform transverse-field chain at exponent 5/2.

## Main result

Sections 11.5 and 11.6 use the exact delayed densities selected in note 74. Suppose a fast sequence exists with speed parameter v = n/T tending to infinity. Write Λ = 1 + log(e+n).

* Each significant real eigenvector of a selected density must still carry large weighted record power after a separate deletion of up to floor(n/Λ^(B+13)) groups on every column, grid, time and level. B is a sufficiently large fixed integer specified before equation (45). No common list is required in this conclusion.
* On a remainder of aggregate weighted mass at least c v², the conditional min-entropy after trimming is at least log n − O(log log n). This uses the normalized law within each retained column, time, grid and level.
* In an interior interval of m cells of length comparable to Λ^B, all but O(m/v) cells have positive signed time-averaged current at least c v/m for each significant real packet. Corollary 22 also forces at least c m v/Λ² cells to maintain positive current together on a common interval for each packet. This last result uses the unmasked currents.

The positive estimate in Section 6 and the signed lower bound in Section 11.5 have different quantifiers. Arbitrary spatial lists are still unavailable for the former. The comparison examples in Sections 11.2 and 12 test the scope of the arguments. Neither is a physical counterexample to the registered problem.

## Reproduction

Run `python -I -B reproduce.py` in this directory with Python 3.10 or newer and NumPy. This checks all 21 hashes in [SHA256SUMS](SHA256SUMS), audits the recorded Lean dependencies, then recomputes the eleven CSV tables. It needs no account or network access. Run without Python optimization.

* `--lean` recompiles [Pair75.lean](formal/Pair75.lean) with Lean 4.35.0 and compatible Mathlib on the search path.
* `--skip-numeric` skips the numerical replay.
* `--tex` builds the manuscript in a separate directory with pdfLaTeX. The included PDF was compiled with Tectonic.

The 70 Lean results cover auxiliary algebra. The analytic estimates and the endpoint statement have no end-to-end Lean proof here. The 80,300 data rows include repeated updates on the same small systems. See [Audit.md](Audit.md) for what was tested.
