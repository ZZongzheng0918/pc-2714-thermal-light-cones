# Scope and reproducibility of note 85

## Status

The strict endpoint of PC-2714 remains open. No public checker acceptance is claimed. The analysis is for the specified homogeneous positive Ising chain. The displacement criterion uses the earlier fast-sequence implication. Extending a positive result on this chain to the whole problem would require an additional argument.

## Proof checks

* The thermal norm in the prefix argument is the real metric on Hermitian observables. Skew-adjointness is used for the full generator before splitting it into shells. Each prefix increment is counted by its actual squared mass.
* The moment bound has a common short imaginary-time interval. The proof does not continue every local observable to arbitrary imaginary time uniformly in volume. For the smooth high-transfer estimate one needs strict slack above half the inverse temperature. The estimate at the equality endpoint in Section 3 uses only the unfiltered product.
* The repeated-flip certificate concerns a modular operator norm. A local list is a chain of events in the interleaving count. An interblock event toggles the root's second bit only after that root has been activated. No subsequent field flip at that root is used. The growth certificate is a sufficient threshold, with no inference of a physical phase transition.
* The pressure estimate on actual interval solutions uses their original synthesis formula. It need not hold for independently chosen spectral truncations. The two times in the overlap can be chosen independently. We use the positive-power mark for the two path orders and do not assume a negative-power reset.
* In the binary conditional entropy estimate the density of the fluctuation is averaged before the entropy is evaluated. Averaging individual entropies in the subtraction would use convexity in the wrong direction. The finest subdivision controls the variance of every coarser one. Omitting zero-mass parents gives an inequality in the required direction.
* In the selected-current example the sender expression retains the prefix through the left edge, which commutes with the interaction. Disjoint receiver annuli permit one square-sum bound. The empty-trigger term vanishes by the matrix reality symmetry before filtering. Later blocks are estimated with a single projection before the block, then summed using the disjoint annuli.
* The distance theorem applies to the first preparation. The second construction changes that preparation and uses one existing physical spin to restore an involution. Approaching the single-site Pauli does not impose its exact initial spatial support. The omitted cut and width pairs can have either sign.

## Recorded experiments

All five studies have 100 settings and 100 steps per setting. Each row contains zero-based case and step indices. The aggregate table numbers its rows from 1 to 100. Only the search and path studies use iterative optimization. These are not 100 independent analytical proofs.

| Study | What was checked | Limitation |
|---|---|---|
| thermal | Five spins, genuine source, current decomposition, two spectral masks and reversal | Finite times and sizes |
| transport | Three spins, a diagnostic signed multiplier, coherent synthesis and label conditioning | Uses five source samples |
| paths | 111,685 parent proposals, 3,379 accepted, all 100 initial trees improved | Dense comparison uses compressed seven-site trees with an optional spectator |
| search | Genuine Gibbs projections, two adjacent subspaces, alternating updates against an independent SVD | Source norm and reachability unrestricted |
| variance | Three spins, eight source samples, binary information gap at three resolutions | Checks the local identities in R9–R12, not the large-volume selection of a level |

The independent exact recurrence in `checks/loops.py` uses nonnegative integers and 8,255 nonzero terminal coordinates. It checks the strict rational comparison before printing a floating-point value. The growth factor squared is approximately 2.11240583. The finite recurrence needs the interleaving argument in Section 6 to imply a statement for unbounded volumes.

The Lean log records twenty auxiliary statements with their axiom lists. These cover portions of scalar estimates, rearrangements and noncommutative sign identities. No challenge file, infinite-volume estimate or complete chain proof is certified by this log. The SHA-256 manifest covers the source, PDF, scripts, tables, proof supplement and guides. See the README for the replay commands.
