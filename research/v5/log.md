# PC-2714 · Research record 5

The preceding draft identified a loss in an abstract projection estimate. The goal here was to use multiplication in the actual spin algebra, checking exactly which hypotheses the resulting proof needs.

## How the argument developed

1. Use the right Gibbs inner product. Orthogonal prefix projection is left-linear over the prefix algebra. It need not preserve the adjoint. To cycle an operator through a partial trace we first place a factor supported entirely on the traced side at the outer edge. The opposite modular order fails in noncommuting examples.
2. At high temperature, expand small imaginary rotations into product words. Estimate histories by the sites they visit. A weighted contraction for conditional expectations gives summable tails. For right multiplication the conjugated sum requires its own tail estimate. The exponential tilt uses a commutator remainder.
3. When a direct bond creates the new endpoint, keep the label of the old endpoint. Its leakage to earlier sites is summable. The remaining square sum saves a square root of a double logarithm at α = 5/2. No extension to arbitrary β by iteration of imaginary time is assumed.
4. Try to remove the entropy cost using unitarity. A family of first-selected, polarized spin cells rules out that step for extended inputs. It is a family of real spin Hamiltonians, but its control operator is already nonlocal. For the same Hamiltonians a true single-site probe is easy to control.
5. Keep the whole weighted coefficient matrix at each cut. Gaussian signs give the upper bound. For the converse read coefficients with rank-one product matrices, leaving the input vector fixed and varying only the output. This cancels a Gibbs-dependent term. Test the forward direction for physical probes and use time reversal to exchange probes.
6. Test a weaker space-time hypothesis on true trajectories. In Eq. (15) the additive term is allowed to grow with scale. The sum of its contributions is O(r) after the front is capped. A proof for general noncommuting systems is missing. Extending the prefix estimates to arbitrary inverse temperature is a second, independent obstacle.

## Finite checks

- [thermal.py](checks/thermal.py) uses 15 noncommuting five-spin examples, including three at β = 0. The correct cyclic identity had residual below 3 × 10⁻¹⁴. The deliberately wrong order is indistinguishable at β = 0 and fails at positive β. The direct and factored layer computations agreed to within 3 × 10⁻¹⁴.
- [rare.py](checks/rare.py) checks 72 individual cells and 12 complete 13-qubit examples. The full comparison sums over every input basis state using the exact permutation, then projects by grouping row and column prefixes. The largest error for Eq. (9) in those 12 cases was below 5.3 × 10⁻¹⁵. The larger-scale tests use the analytic formula, with the overall selection probability omitted as indicated in the code.
- [criterion.py](checks/criterion.py) constructs the projected basis by QR on vectorized Gibbs matrices. It includes 81 signed coefficient comparisons and 162 weighted readouts. Largest coefficient discrepancy was below 7.2 × 10⁻¹⁷. No finite collection of norm ratios establishes the comparison theorem.
- [orbit.py](checks/orbit.py) samples 45 trajectories of 5, 7 or 8 qubits at β = 0.06 and α in {2.05, 2.3, 2.5}. Models include diagonal interactions, dense positive Ising bonds with transverse fields and signed bonds with nonuniform fields. A Pauli Z probe on a transverse-field chain has zero initial long-bond commutator. The time grid uses 129 points and a 65-point check, with γ = α − 2. The maximum sampled ratio of the integral to the bracket on the right of Eq. (15) was 1.470357. Restricting to dyadic L ≥ 2 gave 0.359848. The maximum absolute mesh change on the shared grid was 0.00423. These numbers describe small chains and cannot certify a uniform constant or a continuous-time error bound.

## Prior work

The note cites [Chen and Lucas](https://arxiv.org/abs/2105.09960), [Chen, Lucas and Yin](https://arxiv.org/abs/2303.07386), [Shou et al.](https://arxiv.org/abs/2611.18829) and [Titov's partial solution](https://github.com/OpenRSI-Foundation/physics-commons/issues/851). The companion draft includes the wider bibliography. On the separate issue of complex-time locality, see [Scandi and Alhambra](https://arxiv.org/abs/2612.13803). Their results motivate caution when reasoning from small imaginary times to all temperatures. They are not an input to our estimates.

The private registered task and local account data are excluded. These are research notes and selected results, not an export of any raw session.
