# Signed energy currents and upward transfers across a spin chain

Zongzheng Zhang · Tsinghua University · Research note 26 · 20 December 2026

[Paper](output/pdf/signed-work-v26.pdf) · [中文证明导读](ProofGuide.md) · [Source](src/main.tex) · [Numerical checks](checks/verify.py) · [Original partial submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)

This is a partial result for the homogeneous open Ising chain with coupling J/d^(5/2) at every distance and a fixed positive transverse field. The registered theorem remains open. The paper distinguishes three kinds of estimates.

* **All inputs.** Lemmas 2 and 3 control the entropy comparison for a given operator approximation. Proposition 4 bounds the largest gain by a gap plus a constant times one plus the duration times the upward amplitude. Theorem 1 uses these facts to relax three sufficient accuracy requirements from note 25. It does not assert those accuracies are attained.
* **Controlled inputs.** Theorem 6 uses relative entropy in an interval around the cut and allows arbitrary correlations with the exterior. Theorem 7 supplies a common exceptional projection of small joint Gibbs weight on each fixed chain, without a tensor approximation hypothesis.
* **Conditional sender and pressure tests.** Lemma 10 charges a different gap to each orthogonal input sector, retaining the central loss. Under (4), Theorem 11 gives a common positive sender observable with an exponential Gibbs tail. Proposition 12 requires occupation at least linear in the current at many cuts of a failing witness. Theorem 13 reduces a sufficient test to (4) on a clipped chain and (44) for a signed sum in a finite Gibbs partition function. Both estimates remain to be proved. The signed two-point test (15) can also be used independently.

## Reproduction

Run from this directory with Python and NumPy. The default command checks the release hashes, audits the declarations against the recorded Lean output and regenerates the following diagnostics in memory. It compares all numerical columns to the four CSV files with absolute tolerance 2e-7 and relative tolerance 1e-7. The script also has tighter internal checks for specific identities.

```text
python -I -B reproduce.py
python -I -B reproduce.py --tex
python -I -B reproduce.py --challenge PATH_TO_AUTHORIZED_Challenge.lean
python -I -B reproduce.py --challenge PATH_TO_AUTHORIZED_Challenge.lean --lean
```

The extra options require pdfLaTeX or the authorized challenge and a matching Lean 4.35.0 installation with Mathlib on LEAN_PATH. The repository uses the shared formal directory. The standalone bundle carries a copy of the same files. The challenge and the assembled file containing its definitions are excluded. The 14 additions bring the combined audit to 722 auxiliary statements. In particular SignedWork26.central_loss uses orthogonality in the form of two norm identities. The analytical operator estimates and the registered theorem are outside that audit.

| File | Rows | What is checked |
| --- | ---: | --- |
| [current.csv](records/current.csv) | 112 | Factorization, signed integration, threshold interference and loss, mixed states with memory, entropy derivative |
| [resolution.csv](records/resolution.csv) | 60 | Spectral probabilities and entropy decomposition for one offset |
| [filters.csv](records/filters.csv) | 48 | Total-energy support, Gibbs weights of lowering entries, full matrix bound with two sender sectors |
| [pressure.csv](records/pressure.csv) | 64 | Variational identity for five translated cuts on eight sites. The indicator is 0 for work and 1 for current |

The sharp mask in the finite filter example is used only for the support test and the displayed finite matrix comparison. The analytic proof uses a smooth multiplier. The small pressure experiment sets the clipped half-length to two. None of the numerical data verifies an asymptotic estimate.

The propagation argument in Section 10 uses scale separation and an interaction picture motivated by [Tran et al.](https://arxiv.org/abs/2103.15828). Prior notes and external background are listed with links in the paper. OpenAI Codex assisted the derivations, implementation and checks.
