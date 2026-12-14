# Research log · PC-2714 · sixth manuscript

## Which claim changed

The fifth manuscript left its Eq. (15) open. It was posed as a sufficient estimate for a true single-site orbit, with T bounded by the probe separation. An inert suffix permits a very large time budget for a much smaller active region. The sixth manuscript constructs a counterexample using this freedom. All original two-site distance bounds are retained.

## Main checks

1. The selector field is orthogonal to the fully aligned sender strings. All other strings see opposite auxiliary polarizations in a pair as g decreases. Genericity and inverse bounds are only needed at fixed cell size. First choose the cell, then g, then the number of cells, then h, then append the spectator region.
2. The path denominators reduce to independent Laplace increments. The tail bound uses the total norm on typical collective spin sectors. The short-time bound moves the common rotation through each individual field before taking norms.
3. Projection uses the right marginal inverse. The last sender flips in the selected matrix element, so that projection through the previous site contributes exactly zero. The future cells have a bounded combined trace factor. This check is also performed in a small example. In storage the sender precedes the auxiliary spin, so the code permutes those factors before tracing out the last sender and receiver.
4. A typical real-time anomaly in the numerical echo at h = 0.002 is retained in the record. The signed splitting converges more smoothly than the full echo. The last point uses 55 decimal digits for the eigensystem and phases to avoid subtraction of nearly equal machine numbers.
5. The spatial test keeps the slopes fixed under differentiation. The long-distance tail is bounded by the entropy estimate and a polylogarithmic cutoff. The change of coordinate in the all-temperature argument uses the ranks of regular cuts. Its recursion asks only for intermediate ranks inside the list.
6. The disordered-chain proof uses independence for deterministic collections of disjoint receiver windows. A union bound covers the adaptively selected collection. No independence of neighboring tests is assumed. The local scale test is preserved on restriction by matrix compression.

## Dependencies and remaining work

The proof of Theorem 5 uses the pairwise one-step estimate extracted in Section 13 of [manuscript 4](companion/thermal-cuts-v4.pdf), with its Section 2 recursion and Section 7 output estimate. Proposition 4 uses Sections 2–4 of [manuscript 5](companion/thermal-front-v5.pdf). Those manuscripts include their background references.

For arbitrary interactions the missing step is to control genuinely transmitted motion in regions where the long bonds add coherently. A bound on every input in the full prefix space is too strong. An unrestricted integrated bound on the orbit over the entire interval also fails. The new spatial conditions identify two constraints on any putative fast family. Neither constraint by itself rules out such a family.

No official checker was run on this supplement. It does not contain a proof of the full registered theorem. The auxiliary Lean results and numerical tests should be read within their stated scope.
