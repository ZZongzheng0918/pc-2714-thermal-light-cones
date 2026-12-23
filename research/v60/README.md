# Forward delays and thermal currents at a record scale

Zongzheng Zhang · Tsinghua University · PC-2714 · Research note 60

[Paper](output/pdf/velocity-v60.pdf) · [Chinese guide](ProofGuide.md) · [Source](src/main.tex) · [Checks](checks/verify.py) · [Auxiliary Lean statements](formal/Pair60.lean)

**Partial analytical result.** The special case with a constant nonzero field and all bonds saturated at exponent 5/2 remains open. The registered theorem is more general. There is no change to its checker status.

## Main results

Assume a sequence of faster than linear signals at a fixed thermal tolerance. The scale S maximizes a weighted mean displacement divided by the square root of time. Let V be the mean displacement there divided by S. The argument uses the prior analytical inputs listed in Section 2. It requires independent review.

* Sections 3–5 extract the pulse using the actual Liouvillian spectrum. The aggregate low-frequency error below δ/S is at most a constant times V√δ plus a bounded term. A single fixed annulus preserves a positive pulse and forces a negative value using only positive shifts of the filter. The filter has tails on both sides of time.
* Sections 6–8 minimize vector powers over signed delay measures. Their overlaps are almost constant around the observed overlap, which can exceed the minimum power. A large sum forces a singular-value tail after arbitrary directions are discarded.
* Theorem 6 separates two tests. In (29) the short physical time differences can be removed. In (30) a common low-frequency smoothing of the original histories has a large **squared** singular-value tail. Zero frequency is allowed in this latter test.
* Theorem 8 identifies at least a constant times V⁴ ordered pairs with positive initial products that are negative at the same later center. It concerns products of scalar observations with a time-symmetric filter. If the minimum vector powers have bounded sum, an unbounded number of spatial bands separates the two factors.
* Proposition 9 constructs a commuting spin evolution with a one-site Pauli input and artificial position and jumps. Even exact orthogonality of distinct outputs at every delay is consistent with divergent minimum powers. The jumps do not come from physical cuts. Distant commutators in this example vanish.

Equation (25) and the sublogarithmic bound discussed after (37) are outstanding targets. The v59 scalar kernel uses the inner product of two vector histories at a shared base time. It cannot be identified with a product of separately filtered currents. A sign reversal in the latter does not disprove a plateau in the former.

## Reproduction

Run `python -I -B reproduce.py` from this folder with NumPy, SciPy and mpmath. The script verifies SHA-256 hashes, the Lean source and its recorded axiom report, then reproduces ten tables with 321 rows. The local environment uses Python 3.12 and Lean 4.35.0. The SLSQP diagnostics are numerical and may vary with SciPy and BLAS. The code checks optimality residuals separately from coefficient agreement.

| Table | Rows | Scope |
| --- | ---: | --- |
| currents | 30 | Four spins, genuine width-one jump, two temperatures, three Pauli probes, five times. Real transport, time parity and transfer expansion. |
| scales | 8 | Smooth scalar displacement, the derivative at the record and centered unit differences. |
| forward | 16 | Positive coefficients on a test arc admitting the simple contraction 1+z. Values evaluated at high precision. |
| signed | 30 | Signed convex hull, first variation and oscillation for five vectors in eight dimensions. |
| ranks | 36 | Nuclear tail, projected overlap and squared tail for constructed column maps. |
| separated | 85 | Short and long separation probabilities for a Gaussian. This tests the density estimates alone. |
| bands | 36 | Signed deletion of three band offsets. |
| spectral | 24 | Finite odd spectra and sharp common frequency cutoffs. |
| lattice | 20 | Nonnegative weights with excluded shifts, exact balance up to truncation and numerical error, simultaneous signs. The example uses a finite-regularity sinc power with the same frequency gap. |
| spinclock | 36 | Binomial Gibbs packet in (36), compressed multiplication, mean displacement and translation error. N and q are varied independently, using the unrounded position. |

Run `python -I -B reproduce.py --lean` with Lean and the matching Mathlib on the search path to recompile the [41 auxiliary statements](formal/Pair60.lean) and check their axiom lists. [Compilation record](formal/Pair60.lean.log). These statements check algebraic steps under explicit hypotheses. They do not formalize the spin-chain estimates. The numerical tests likewise cannot establish the asymptotic statements.

Use `python -I -B reproduce.py --tex` for a local pdfLaTeX rebuild with the required packages, or use Tectonic in a copy of the source folder. PDF bytes can vary with the engine and fonts. The included PDF was produced from the supplied source with Tectonic.
