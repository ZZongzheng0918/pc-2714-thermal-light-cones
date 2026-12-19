# Proof guide for research note 18

[Paper](output/pdf/critical-magnetization-v18.pdf) · [Source](src/main.tex) · [Finite checks](records/cells.txt) · [Lean record](../../formal/records/lean.txt)

## Dependencies and review questions

1. Theorem 1 is conditional on Eq. (5) at exponent 5/2. In Section 3 the faster auxiliary cut is used only past a distance of order $T(1+j)^4$. Shorter rotation allowances may be padded in the moment comparison, even when projections precede that auxiliary cut. Only the extra terminal rotation in Section 5 changes the physical test cut.
2. Lemma 2 moves a weighted column through the inverse Gram map before replacing the separated rotation by the full one. Check the summable spatial commutator kernel and polynomial time dependence in Note 4, Section 4. The additive column error uses the sum of absolute coefficients. The Hilbert term uses their Euclidean norm. Section 5 changes the additive error bookkeeping in Note 15, Proposition 6. Each mark stores its input before the initial projection. Check that the later operations fit the declared path budget.
3. Theorem 3 is an unconditional upper comparison, with the event enlarged to subintervals of the same box. Lemma 4 uses an interval exit expansion after an interaction-picture split. In Lemma 5 the cardinality weight permits distant pairs. Equation (20) is a bound on the entire difference of the two long generators. It uses the distance to the nearer endpoint and the removal of the crossing bonds. Equation (24) includes the cost of all later projections, including polynomial inverse Gram approximations. A norm approximation to the original path after dropping projections is not claimed.
4. Section 10 is an obstruction for arbitrary initial data. It does not produce a trajectory satisfying the dressed-start hypothesis.
5. Theorem 6 uses the order inequality (28) on Gram matrices. The Neumann expansion is cut off in total degree before expanding its factors into bare resets and unitary pulses. The extra controls need only linear cost in $1+j$. The power $b(P)$ can grow linearly with the requested inverse-power accuracy $P$. Equation (30) is sufficient and remains open. The Gibbs-weighted bound (31) holds separately for each controlled experiment. It does not bound the supremum over arbitrary long prefixes.

## Reproducibility

The new Lean fragments [CellMass](../../formal/src/CellMass.lean.inc) and [BandWidth](../../formal/src/BandWidth.lean.inc) check scalar and finite-sum steps. The operator lemmas are paper proofs. The [script](checks/cells.py) tests time ordering, transport of a projection range, two-point functions, domination by a reset, an adjoint-channel optimization with its maximizing state, the power column bound and the coherent product example. The tests are finite diagnostics. Companion notes 4, 14, 15 and 17 supply the cited earlier estimates.
