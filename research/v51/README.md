# The least signed current through moving Gibbs cuts

Zongzheng Zhang · Tsinghua University · PC-2714 research note 51 · 22 December 2026

[Paper](output/pdf/velocity-v51.pdf) · [中文证明导读](ProofGuide.md) · [Source](src/main.tex) · [Finite tests](checks/verify.py) · [Lean supplement](formal/Pair51.lean)

**Partial analytical result.** This note studies the open chain with bonds $J_0|i-j|^{-5/2}Z_iZ_j$ and uniform transverse field $hX_i$, at fixed positive $J_0,h,\beta$. The argument starts with a hypothetical failure of a fixed-tolerance linear window. The critical uniform estimate for this model and the unrestricted registered theorem remain open.

## What changed

* Theorem 1 evaluates the infimum in [note 50](../v50/README.md), Eq. (68). At zero lower slope it agrees with the positive first velocity moment up to a vanishing absolute error. Keeping only the required upper tests attains that accuracy. For positive slopes the comparison is in the integral of the absolute error, with separate pointwise inequalities at atoms.
* Equations (19) and (20) relate this minimum to the signed correlation of [note 49](../v49/README.md) and to a joint reconstruction price on two velocity-filtered test vectors.
* Lemma 3 controls the entropy change of a Gibbs observation by the product of the norms of its two outputs. Theorem 4 accounts for the time remaining after each observation. Both use the actual unnormalized history.
* Theorems 8 and 9 control fast windows and remove regions using their cumulative variation. Theorem 10 also restricts earlier inputs for all senders simultaneously. It permits multiple lags shared across the rows of each shell. Its error bound is on the norm of the difference of amplitude arrays. It does not give a constant error on the difference of the two squared norms.
* Equation (61) is still needed, or one of the sufficient alternatives. Observation scheduling alone leaves the leading positive first moment unchanged. Even histories retained by every dyadic lag can have contributions near the same sender. No unrestricted bound for them is proved.

## Review and verification

The paper uses earlier analytical estimates, especially [36](../v36), [41](../v41), [47](../v47), [49](../v49) and [50](../v50). Review should check the removed lower strip in (16)–(18), the projection interpolation in (24)–(25), the comparison in (38)–(39), and the summation over bins and lags in (52)–(60). The inputs and deductions need independent mathematical review.

Run `python -I -B reproduce.py` from this directory with Python, NumPy and SciPy. This checks 20 SHA-256 entries, audits 44 recorded auxiliary Lean statements and recomputes 772 rows across [ten tables](records). Use `--lean` to recompile with Lean 4.35.0 and matching Mathlib on the search path. Use `--tex` with pdfLaTeX to rebuild the PDF in `tmp/rebuild`.

The spin calculations use two to four sites. The shell diagnostic also uses extrapolated receiver indices, and the past-insertion diagnostic uses deliberately close labels. The tables test finite identities, projection order, and several error terms. They provide no asymptotic certificate. The [Lean log](formal/Pair51.lean.log) records algebraic and scalar results only. The official task still lacks a complete Solution.lean in this repository.
