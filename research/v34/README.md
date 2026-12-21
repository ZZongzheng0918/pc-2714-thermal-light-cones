# Local entropy gains and a two-copy test

Zongzheng Zhang · Tsinghua University · 21 December 2026

[Paper](output/pdf/local-gains-v34.pdf) · [中文导读](ProofGuide.md) · [TeX source](src/main.tex) · [Numerical checks](checks/verify.py)

## Results

For a general one-dimensional two-site Hamiltonian at the inverse five-halves power, Theorem 1 of this analytical draft gives a polynomial bound on the symmetric Gibbs-weighted single-site commutator up to time $cr/(1+\log\log(e+r))^\kappa$ for every $\kappa>1-1/\sqrt{2}$. The key change from [note 33](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/bdbc61367772f004bdd07f5b02f7bb6e28afe517/research/v33) is to average the local differential before transporting a cut. This removes the smoothing radius from the information-dependent gain. The argument depends on the earlier notes and requires independent mathematical review.

Theorem 4 gives a separate sufficient condition for a constant velocity in the saturated transverse-field model. Lemma 6 and Proposition 7 isolate a thermally small event and remove certain projected tests. The signed response in (39) is open on the remaining near windows. For the exchange ideas see the related community work on [PC-8325](https://github.com/OpenRSI-Foundation/physics-commons/issues/3882) and [PC-11318](https://github.com/OpenRSI-Foundation/physics-commons/issues/3925). Neither is a solution of PC-2714.

This is a partial analytical result. Neither the unrestricted linear window at the endpoint nor the registered Lean theorem has been established.

## Reproduction

Run `python -I -B reproduce.py` here with NumPy and SciPy installed. The script verifies SHA-256 entries, matches the Lean audit to all named auxiliary theorems and repeats the finite checks. The repository uses a shared formal directory. The separate archive includes a copy. The four tables give 160 data rows.

| Table | Rows | Scope |
| --- | ---: | --- |
| [gaps](records/gaps.csv) | 32 | Strict rational margins in the repeated transport step, with displayed values rounded |
| [grids](records/grids.csv) | 24 | Coarse versus fine cell sums and 512 interval samples per array |
| [swap](records/swap.csv) | 64 | Dressed positive and complementary outcomes on three and four spins, including the signed response integral |
| [smoothing](records/smoothing.csv) | 40 | Finite truncations of the nonincreasing envelope and its smoothed sum |

The optional flag `--tex` rebuilds the paper with pdfLaTeX. To regenerate the local Lean file from a separately authorized copy of the official task, add `--challenge PATH_TO_CHALLENGE`. Add `--lean` to recompile with Lean 4.35.0 and the matching Mathlib environment. The audit contains 928 auxiliary theorems, including 28 additions in Swap34. These statements do not formalize the main theorems or supersede the official checker.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with analysis, literature comparison, writing, verification and formalization.
