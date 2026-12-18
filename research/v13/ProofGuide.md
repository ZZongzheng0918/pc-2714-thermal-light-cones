# Proof guide for note 13

[Manuscript](output/pdf/ordered-transmission-v13.pdf) · [Source](src/main.tex) · [Earlier field analysis](../v12/output/pdf/field-response-v12.pdf)

The main target remains open. All statements on propagation are analytical arguments that depend on estimates from the earlier manuscripts. No independent review or official full-solution verification is claimed.

## Two comparisons of the same sample

1. **The two field variables.** Theorem 1 uses the original Gibbs vector and final orthogonal cut even while the field in the two intervals changes. A Duhamel comparison in frozen sectors costs the interaction across their boundaries. It avoids comparing thermal states by the volume of the field change. The two new intervals can each have critical length. Equation (3) is a comparison of signed integrals. No uniform pointwise derivative bound follows.
2. **Independent activation.** Theorem 3 uses configurations in which at least one critical interval is inactive. Removing the all-on mask gives the stated near-terminal profile. For the shorter lengths in [note 12](../v12/output/pdf/field-response-v12.pdf), Section 5 uses the rank estimate from that paper before specializing to power-law slack. Section 6 explains how the moving thermal reference can itself concentrate the response close to the terminal field.
3. **Original parameters.** Equation (29) retains the separated families and lower endpoint of note 12, Eq. (18), as well as the entire scalar integral of Eq. (17) there. It follows from the two earlier endpoint identities and the new positive test. Replacing the Gibbs factors separately at each short interval has not been justified.

## Dynamical arguments

- Sections 7–10 use the transfer argument of [note 4](../../submission/thermal-cuts-v4.pdf), Sections 4–7, 10 and 12–14. The direct sum in Theorem 5 has one shared left coordinate. In particular, the ratios of partition functions after deleting the distant interaction are the same for both coordinates of the output. The number of changes in the exponent of a small error in Section 9 is bounded independently of the number of gates. The signed sum left by Theorem 6 may have substantial interference.
- Theorem 7 is independent of Theorems 1–6. It uses only weighted propagation and moment stability from note 4. Alternate disjoint pairs of live registers, using a fresh output register only on the last edge in the terminal segment. Orthogonality gives the first identity in (24) and a conserved sum gives the second. The reference permutation empties the live part within the last twice-as-many slots as registers. In the telescoping comparison, a discrepancy is projected on the left. Its remaining flight is too short to reach the final measurement in the weighted estimate.
- To prove the reverse bound first use a flat input across all registers. Its free evolution agrees exactly until the output opens. Decompose the final vector at an earlier cut and transport backwards within the short segment. The squared errors in (27) telescope in the cut average, up to two end strips. Contraction compares with the input that leaves the last group empty. This proves (23). The construction needs neither independence of paths nor exact nesting of the thermal projections.
- Equation (28) and [note 10](../v10/output/pdf/projected-variation-v10.pdf), Theorem 2, reduce a sufficient condition for the full problem to vanishing exit probability along all the stated sequences. Energy conservation gives only an upper bound of one.

## Lean and finite computations

The 58 earlier fragments remain unchanged. The [audit](../../formal/records/lean.txt) covers 387 named statements, including 370 inherited ones. Each declaration uses at most the standard axioms allowed by [the assembler](../../formal/assemble.py).

| New source | Count | Scope |
|---|---:|---|
| [Gates](../../formal/src/Gates.lean.inc) | 6 | Rectangular differences, telescoping, cancellation and error bounds |
| [Corner](../../formal/src/Corner.lean.inc) | 5 | Scalar expectations, endpoint layer, separation and matrix identities |
| [Relay](../../formal/src/Relay.lean.inc) | 6 | Sum and energy of a pair under orthogonal splitting, exit balance, counting, scalar estimates and telescoping |

The analytic spin estimates, asymptotic limits, register routing and full theorem have not been formalized end to end. Running the script with a local authorized challenge checks source assembly against the saved digest. Passing `--lean` also recompiles it.

The [finite script](checks/gates.py) uses SciPy transport and explicit diagonalization, independent of Lean. Its [record](records/gates.txt) includes a five-spin four-corner comparison with direct numerical integration of both time orders, a filtered variance diagnostic, six-spin schedules, a bounded synthetic table for the activation identity and two five-spin tests of the terminal swap rule. The latter verify the energy and vector identities, no output before the terminal slots, the ordinary-suffix telescoping identity and contraction relative to a flat input. Finite tests do not establish large-distance decay.
