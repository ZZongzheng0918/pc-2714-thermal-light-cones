# PC-2714 · Research note 78

**Local detectors for signed thermal currents**  
Zongzheng Zhang · Tsinghua University

[Paper](output/pdf/velocity-v78.pdf) · [Proof guide / 中文导读](ProofGuide.md) · [Checks and limitations](Audit.md) · [100-step summary](iteration-summary.csv) · [Source](src/main.tex)

This note gives partial results on the one-dimensional saturated positive Ising interaction with exponent 5/2 at fixed positive transverse field and inverse temperature. The registered problem and the removal of the endpoint loss are open. The signed lower bounds use the hypothetical fast sequence in equation (5). The tag separation and the short-time observation theorems do not assume that sequence.

## Main results

* Section 4 constructs the delayed inputs with independent position and slot choices. The two signed tests and the receiver rank test use one reconstruction.
* Section 6 isolates a common middle interval for the signed current and the true nonlinear source. The dropped early interval is estimated in net amplitude. The last interval is controlled in absolute received integral.
* Section 8 gives two false positives for conditional thermal excess and excludes the full family of controlled strings with a bounded reading cost from the spin orbit. The individual-tag proof accounts for normalization by arbitrarily small probabilities. Physical tag projections are a stricter hypothesis than the dressed Gibbs cut measurements.
* The Appendix proves sharp observation orders, reconstructs the cut packets and gives a two-sample version in physical time.

## Reproduction

Run from an extracted copy with Python 3 and NumPy. The default command verifies the manifest, audits the stored Lean output, and recomputes the finite tests. The optional Lean run needs Lean 4.35.0 with matching Mathlib on the search path. The optional TeX build uses pdfLaTeX. The supplied PDF was compiled with Tectonic.

```sh
python -I -B reproduce.py
python -I -B reproduce.py --skip-numeric --lean
python -I -B reproduce.py --skip-numeric --tex
```

The Lean file contains auxiliary algebra only. No official checker acceptance is claimed. The linked earlier notes are fixed by commit in the paper. The parent repository's text, data and code licensing terms apply.
