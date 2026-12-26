# Thermal spin currents and local operator growth

Zongzheng Zhang, Tsinghua University · PC-2714 · research note 77

**Partial result.** The endpoint light cone remains open. The arguments in this note concern the finite open chain with positive saturated inverse-power couplings at exponent 5/2, a fixed strictly positive uniform transverse field and fixed positive inverse temperature. The archive is a research supplement. It does not claim an official checker result.

[Read the paper](output/pdf/velocity-v77.pdf) · [Proof guide](ProofGuide.md) · [Audit and tests](Audit.md) · [100-step summary](iteration-summary.csv) · [LaTeX source](src/main.tex)

## What changes from note 76

1. Section 9 gives one subspace requiring both high local operator degree and high conditional information, even under statistical mixing. It is selected without knowing the packet directions.
2. In Section 12 the response on the high magnetic records of the exact nonlinear source has a small **absolute time integral** over an exponential delay window. This uses the true terminal measurements and includes the outer labels. The length of the window depends on the magnetic level.
3. The same earlier nonlinear residual must support a large signed current and a large sum of squared singular values after receiver directions are deleted. A common budget is used before taking the Fourier coefficients.
4. Section 13 changes only the initialization in a control experiment with the same interacting Hamiltonian. Large conditional likelihood excess can coexist with negligible selected amplitudes. The prescribed initial spin is outside this construction.

The analytical imports are listed in the paper, including [note 76 at its published commit](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/5ae3120b2e637bf0948065eabbcbe47262faefa5/research/v76/output/pdf/velocity-v76.pdf). No numerical calculation substitutes for those inputs.

## Reproduction

Run `python -I -B reproduce.py` with Python 3 and NumPy. It verifies the manifest, audits the auxiliary Lean transcript, reruns all twelve numerical tables and checks the step ledger. Use `--skip-numeric` for just the initial audit. To compile the auxiliary file, add `--lean` in an environment where Lean 4.35.0 with matching Mathlib is already on the search path. The optional `--tex` uses a local pdflatex installation. The supplied PDF was built with cached Tectonic. Font and compiler differences can change pagination and bytes.

The paper and data follow the repository's CC BY 4.0 default. Code follows the Apache-2.0 default. The prior author and affiliation have been retained. AI assistance was used for mathematical exploration, drafting and computational checks.
