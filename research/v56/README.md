# Conditional entropy and signed currents

**PC-2714 · Research note 56 · Partial analytical result**
Zongzheng Zhang · Tsinghua University · 22 December 2026

[Paper](output/pdf/velocity-v56.pdf) · [中文证明导读](ProofGuide.md) · [Source](src/main.tex) · [Note 55](../v55/README.md)

## Main results

Consider the saturated, positive open Ising chain at exponent $5/2$ with a fixed uniform nonzero transverse field and fixed positive inverse temperature. Assume for contradiction a one-site signal of fixed size with $v=n/T$ tending to infinity. All constants may depend on the fixed parameters and the signal tolerance. The arguments use the earlier analytical estimates cited in the paper.

- **Theorems 1 and 7.** The joint matrix in [note 55, equation (42)](../v55/output/pdf/velocity-v55.pdf) uses two filters related by an exact time derivative. We take all width coefficients equal to one. Dividing by $qv_N$ of order $v$ gives a signed diagonal approximation with trace error $O(1+\lambda v)$. For the modified lower cutoff $\lambda=1/v$ the error is bounded for every singular-value tail. At a fixed cutoff the second term must be kept.
- **Theorem 6.** Both projected endpoints of a retained pair must have large conditional entropy per unit mass. Around them the original orbit must satisfy entropy and mass tests at all the windows in (22). Lags and centers may be chosen separately in each bin. The errors are absolutely summable over dyadic widths.
- **Theorem 9.** Use one spectral position measure at each time. On a set of space-time mass at least $c v^2/M$, at least $c'v^2$ widths must pass the tests at a common point. Here $M=1+\log(2+\Lambda)$ and $\Lambda=1+\log(e+n)$. The central times are in the physical propagation interval. The tests use the unmeasured orbit.
- **Theorem 10.** The conditional strip cost enters (48) at weight $1/d$. A failing sequence requires $\int_0^1\Psi(t)\,dt\ge c v^2$. The pointwise current bound (49) yields the joint matrix estimate (50). Equation (51) gives a simpler sufficient test with just one radius and lag per width.

**Open step.** A length-independent bound on the average of (48) or (51) would exclude this failure sequence. Another sufficient estimate is a surviving signed diagonal tail of order $o(v)$ in (35) at rank $\lfloor q/4\rfloor$. The estimates here establish neither. The critical double logarithm, the general registered problem and its Lean target remain open. Independent review is especially useful for the array entropy inequality, the independent choices of times, and the use of selected rows in receiver synthesis.

## Reproduction

Run `python -I -B reproduce.py` from this directory with Python, NumPy and SciPy. It verifies the 26 hashes in [SHA256SUMS](SHA256SUMS), checks the recorded dependencies of 41 auxiliary statements, and repeats 3,561 finite cases in [16 tables](records). Use `--lean` with Lean 4.35.0 and a compatible Mathlib search path to compile [Pair56.lean](formal/Pair56.lean). The [log](formal/Pair56.lean.log) includes its source hash. The supplied PDF was built using Tectonic. The optional `--tex` flag uses pdfLaTeX.

| Checks | What is tested |
| --- | --- |
| [phases](records/phases.csv), [frequencies](records/frequencies.csv) | Derivative sign, exchange identity, linear phase remainder, and cut kernel in finite frequency sums with a spline filter |
| [spatial](records/spatial.csv), [tails](records/tails.csv) | Interlaced subtraction and the trace-distance inequality for singular-value tails |
| [completion](records/completion.csv), [conditional](records/conditional.csv) | Block completion, derivative of the weighted norm, both orientations and the exact correction when splitting a Gibbs density |
| [endpoints](records/endpoints.csv), [pairs](records/pairs.csv), [lagged](records/lagged.csv), [magnetic](records/magnetic.csv) | Real spin chains on four and five sites, adjoint inequality, centered matching signs, projection insertion, lag decomposition and rotating magnetic sums |
| [clocks](records/clocks.csv), [position](records/position.csv) | Positive-time integration on three and four sites and an explicit position spectral measure on three sites |
| [windows](records/windows.csv), [centers](records/centers.csv), [multiplicity](records/multiplicity.csv), [conditional_min](records/conditional_min.csv) | Parameter powers in log coordinates, overlapping intervals, counting and the minimization with choice-dependent errors on constructed arrays |

The finite chains are too small for the separation hypotheses. Large-width parameter checks use real logarithms without integer rounding. The Lean calculations concern algebra, sums and scalar inequalities. The analytical estimates and their constants have not been verified by a formal checker.
