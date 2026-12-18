# Proof guide for research note 15

[Paper](output/pdf/moving-cuts-v15.pdf) · [Source](src/main.tex) · [Note 14](../v14/output/pdf/suffix-moments-v14.pdf) · [Note 4](../../submission/thermal-cuts-v4.pdf)

The paper uses the dressed Gibbs cuts, short imaginary-time comparison, concentration and entry and exit lemmas of note 4. It uses the rectangular row representation, boundedness of cut projections, short-time product decomposition and one-step comparison of note 14. The analytical arguments, including these dependencies, need independent review.

## Results and dependencies

- **Theorem 2, pages 3–8.** The sharp rate concerns a bound of the form $C_0\exp(Tg(v))$ on the ratio of moving moments for all inputs. Both the constant and the exponent are uniform in the chain. This does not assert that the physical propagation speed has this power.
- **Theorem 1, pages 2 and 9–14.** The denominator exponent is attained. It is $b=(5/2-\alpha)(3-\alpha)$ strictly below $5/2$. At $5/2$ the denominator is $(1+\log\log(e+r))^{3/4}$. Theorem 1 gives polynomial decay within the corresponding window. The upper half of Theorem 2 suffices here.
- **Equation (21), page 15.** The new sample index range includes the endpoint power and an expanding interval at $5/2$. The proof uses the comparison with no exchanges from note 14, equation (24).
- **Propositions 7 and 8, pages 15–17.** These are sufficient criteria for linear propagation. Their hypotheses remain unproved for the full class. The path starts with a dressed projection and includes only logarithmically many operations. The second criterion allows a polynomially small error in Hilbert norm.
- **Section 9, pages 18–19.** For an arbitrary correlated input with an exactly thermal right marginal, the log moment can grow at least as a power of time. In particular for $\alpha\le 17/8$ the unsmoothed sum criterion would fail on the larger input class. This construction does not concern the actual single-site probe.

## Checks that matter most

1. In (5) domination in both Loewner directions implies the norm bound by a contraction between square roots. The positive upper bound in (6) must be supported on the new suffix. In the short-time proof take the absolute value after congruence on the **smaller** suffix, then extend by identity. Taking an ordinary absolute value inside a nontracial norm is not justified by monotonicity.
2. The coefficient of the far error in (7) is two at linear order. The last term must be handled by a positive majorant at the intermediate cut. The short-distance estimate is used only outside the moving auxiliary radius in Lemma 5.
3. In the first lower bound the pre-existing left sign selects an orthogonal right superposition. Both reference suffix Hamiltonians vanish. The gain is exactly $2^{qN}$ for every temperature. The physical two-site commutator for this same diagonal model is small.
4. Equation (15) must have constants independent of the number of marks. Sum the cost per group against its own term of (14). For the other errors group the bonds before the earlier comparison. No extra sequence of transports is attached to the partition.
5. In Proposition 6 the second half begins at least $vT/2$ to the right in both subgaps. Thus the remote sum can only decrease. The factor $c_j-c_{j-1}=1/T$ pays for the static non-nesting error. The restriction $BTF\le\varepsilon/100$ may be doubled only in the first step. The new mark in the second step is evaluated by that first step, calling the induction hypothesis only at strictly smaller height.
6. The cap is inactive whenever a new mark is inserted. In (17) the linear part of the threshold is $T v^{-\kappa}$, and the term proportional to height absorbs all powers of $T$ in the additive error. At the outermost level use only the empty prefix.
7. The path criterion uses an allowance clock even for negative or zero times. Newly inserted marks are paid by a supremum over continuations with at most ten operations per descent. The smoothing extension applies the low spectral part to the full vector and bounds the high-part residual by the absolute crossing sum. It does not require a common approximant across all marks.

## Reproducibility

The [Lean record](../../formal/records/lean.txt) covers 430 named auxiliary results. The 63 earlier fragments are unchanged. [Order](../../formal/src/Order.lean.inc) adds eight order and scalar lemmas. [Velocity](../../formal/src/Velocity.lean.inc) adds nineteen results on the exponent identities, moving frame, slack inequalities and examples. These do not formalize the new operator inequalities, full simultaneous induction or registered conjecture.

The [finite script](checks/velocity.py) checks signed noncommuting test matrices and positive bounds, both block constructions, rational balances and finite radius sums. It also uses the actual dressed projections on five spins with zero and nonzero uniform fields. The stationary-moment changes for the latter only test the failure of exact diagonal invariance. The numerical experiment cannot establish the uniform path criterion. See the [record](records/velocity.txt).
