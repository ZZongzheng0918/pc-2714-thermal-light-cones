# Proof audit for note 68

## Analytical dependencies

The constants below are uniform in the chain length. This note uses earlier analytical inputs, each pinned to the revision in the bibliography. It does not replace independent validation of those papers.

|Input|Where used|Boundary of the claim|
|---|---|---|
|41 §§3–4 and 65 §2|Ordered gaps, projection arrays and receiver synthesis in (10)–(11)|The list uses formal endpoints. The physical receiver has its own grid and physical extensions.|
|62 §6|Commutators with normalized weighted spin columns|An omitted suffix acting on the projected range requires the separate covariance estimate in §3.|
|66 §§2–4, 6 and 10|Channel formula, zero-lag lower bound and the two-packet test|The physical lower bounds use the fixed probe and admissible masks. Upper estimates hold for more general masks.|
|67 §§3–6|Tests on the selected receiver in Proposition 9|Both entry arrays have small early norms. This is rechecked after deleting zero in the output. The old and new channel signs need not coincide.|

## Stress tests of the proof

1. The common sender and receiver trees are isometries on the total output. A leaf or a sum of leaves need not be a projection. In Lemma 3 only the individual ancestor error incurs the square root of the count of nearby ancestors. Charging the freezing error the same factor could lose summability.
2. Theorem 4 uses the operator estimate on the full channel space before any projection by input magnitude. The factorial estimate in Theorem 5 uses commuting left and right differences. None of the physical cut projections is assumed to commute with the others.
3. The signed reduction is a norm estimate. A fixed integer difference of scores gives orthogonal input and output blocks. Absolute entrywise truncation with independently chosen signs is not justified by this argument.
4. A center in (32) can depend on time and grid. A single common center in (35) is used for both packets. Neither center depends on the particular record at that grid and parameter. Proposition 10 shows the failure of the borderline lower-tail weight in the abstract class only.
5. In Theorem 11 the short-time rotation uses the incident sum and the field sign for exp(+itH). The initial block is a product before time filtering. No independence is assumed after filtering. Tail bounds on unnormalized vectors are strong enough to absorb the normalization cost of order √m. The energy filter is followed by conjugation subtraction, a symmetric time difference and a fixed annular projection. The last-label approximation follows by averaging over exterior eigenstates, not by treating a noncommuting subtree as a single cut.
6. Theorem 11 has an unrestricted nonlocal input. Neither a single-site representative, a large signed current nor a failure of the thermal propagation statement follows. The moment condition is sufficient. Its failure on a broader class does not make it necessary for a proof on the smaller class.

## Computational checks

|Table|Rows|Purpose|
|---|---:|---|
|[scores](records/scores.csv)|84|Weighted column truncation and translation on spin strings, including the full integer range of offsets|
|[thermal](records/thermal.csv)|48|Four-site thermal transports, projection noncommutation and tree isometry at four grid shifts|
|[tilt](records/tilt.csv)|56|Mixed differences in reverse order and exponential comparison against a direct matrix expression|
|[blocks](records/blocks.csv)|56|Integer-score diagonals, retained drop, upper sender and lower receiver implications on synthetic arrays|
|[example](records/example.csv)|24|Exact normalization and one adjacent pair in the abstract example, suppressing the common filter value|
|[recovery](records/recovery.csv)|48|Four to eight spins, both signs of time, field rotation, log moment, a finite filter, annular symmetry and primitive|

On the tested grids the largest tree mass discrepancy was below 1.5 × 10⁻¹⁵. The largest sampled commutator norm was about 0.062 in Frobenius norm. The recovery experiment uses a small finite system, triangular time density and explicit frequency annulus for the filter identities. It does not realize the asymptotic exterior selection in Theorem 11. These diagnostics check local formulas and normalization. They cannot validate the existence of uniform constants or asymptotic tail bounds.

The [Lean supplement](formal/Pair68.lean) checks 33 conditional scalar, complex and ring identities. Its [recorded output](formal/Pair68.lean.log) lists dependencies per statement. The physical analytical estimates are not Lean theorems here. The project remains partial.
