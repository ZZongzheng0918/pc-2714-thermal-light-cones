# PC-2714 research record

Zongzheng Zhang, Tsinghua University. Fourth research draft of 14 December 2026. OpenAI Codex assisted with mathematical development, literature review, the manuscript, Lean and numerical diagnostics.

## Question and scope

[PC-2714](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2714) was present in the public catalog under PC-002714, with status open. The private Lean challenge was inspected under authorized access. It requires a positive time coefficient for every fixed tolerance, uniform in the finite chain and couplings for the entire interval 2 < α < 3. The attached research is a partial result. The unmodified full-statement checker stopped at the missing Solution.lean file on the preceding research draft. The current package still has no full solution. Its auxiliary modules have a separate verification path.

The first theorem gives the stated linear window with power decay above 5/2. Theorem 8 covers a class of oscillating interactions for the full range. Theorem 9 gives power decay in a longer asymptotic window than the one in [issue 851](https://github.com/OpenRSI-Foundation/physics-commons/issues/851) for the remaining exponents. The two results make no ordering claim about the constants, numerical exponents or usefulness at a particular finite distance. There has been no independent review.

## Intellectual dependencies

- [Chen and Lucas](https://arxiv.org/abs/2105.09960) and [Chen, Lucas and Yin](https://arxiv.org/abs/2303.07386) give the context for the question.
- [Kimura and Kuwahara](https://arxiv.org/abs/2403.11431), Theorem 1, equation (19), is the external thermal clustering result used in Lemma 3.
- [Titov's proof at a pinned revision](https://github.com/DTitovAI/physics-commons-research/blob/ea269344961d01b05a53e80e4d3777d1271d53d9/pc-2714-thermal-propagation/proof.md) supplies the variance bootstrap, imaginary-time comparison and centered block clipping. The manuscript rederives and cites these inputs. See also [Shou et al.](https://arxiv.org/abs/2611.18829) for the clipping approach at infinite temperature.
- [Foss-Feig et al.](https://arxiv.org/abs/1410.3466) motivate the short- and long-range split. [Hastings](https://arxiv.org/abs/0706.4094) and [Capel et al.](https://arxiv.org/abs/2310.09182) supply the belief-propagation identity. [Balister](https://arxiv.org/abs/1909.08777) discusses Rudin–Shapiro polynomials.

The work to examine here is the transfer between dressed cuts, the recurrence without nesting, the obstruction in Section 8, the spectral condition, and one-sided smooth clipping in Section 10, the global approximation obstruction, the weighted fluctuation estimate and the directional criterion in Sections 11–13. No priority claim follows from this comparison.

## Verification scope

Lean 4.35.0 compiled [Propagation.lean](formal/Propagation.lean) and [Tail.lean](formal/Tail.lean) using the available Mathlib cache. See [the first module's reports](records/lean.txt) and [the adaptive estimates](records/tail.txt). Each result uses only propext, Classical.choice and Quot.sound.

| Lean theorem | Content |
|---|---|
| split | Operator inequality underlying the midpoint decomposition |
| scalar_step | Scalar quadratic error budget |
| propagate | Induction with a supplied recurrence and profile conditions |
| power_transfer | Real power profile, assuming the input estimate, recurrence and numerical slack |
| radius_identity | Closed formula after multiplication by the denominator |
| AdaptiveCut.combine | Scalar constants in the adaptive induction |
| AdaptiveCut.transfer | Adaptive induction for an admissible radius schedule |
| MomentCut.step | One-step additive error calculation |
| MomentCut.compose | Induction with two input norms, given the split and scalar profile |
| MomentCut.freq | Ordering inequality used for the frequency filters |

The quantum dynamics estimates, construction of the radius schedule, weighted fluctuations and transition to the stated thermal norm are analytical. The official Lean theorem has not been proved. The nine Python programs supply diagnostic tests, including a clipped model in which the containing interval determines cut membership. Numerical success says nothing by itself about uniformity in volume.

## Remaining obstacle

For unrestricted left Hilbert–Schmidt input, the exact example in Section 8 saturates the loss of half a power in the one-step estimate. At the endpoint it rules out polynomial decay for such transfer at fixed positive multiples of distance. It does not rule out a tolerance-dependent coefficient for physical inputs. Extending the proof requires using information about the input produced by a single-site operator, or another way of limiting coherent transfer. Replacing a distance-dependent logarithm by a fixed constant would invalidate the present global rare-event estimate.

The [artifact chronology](trace/chronology.md) is a summary prepared from recorded file and test events. It excludes credentials, private challenge data and raw chat content.

## Development and reproducibility

- First draft. Used a three-piece chain and a midpoint decomposition. Treating the cut subspaces as nested failed on noncommuting chains. The static defect fixes that step. A commuting rank-one example saturates the transfer estimate on unrestricted inputs. The original hybrid argument paid D^(5−2α) (log D)^7 in the lower range. The first power-profile formalization needed an explicit substitution of the radius recursion.
- Second draft. Replaced the fixed margins by adaptive cuts, bounded the sum of radii using the integral of the one-step tail, and clipped a sending column before multiplying by the receiver. This changes the denominator to D^(5/2−α) below 5/2 and log D at the endpoint. A smaller uniform cutoff can destroy global Gibbs overlap, even for independent commuting cells. The intermediate Lean proof failed on positivity and multiplication order. The corrected proof is Tail.lean.
- Third draft. Split the weighted sum at a strip chosen by squared coefficient mass. Keeping both adjoining crossing families intact reduces the power criterion to a one-way infinity-to-two norm for the direct rectangle. For α = 9/4 and γ = 2/3 the example gives a forward exponent of 13/12 and a reverse obstruction of 11/12. The proof of the latter is analytical.

Run `python -I -B checks/NAME.py` with NAME in finite, shells, clipped, one_sided, affinity, directional. The first scripts include checks of earlier estimates retained for comparison. The final script checks a six-spin example, rectangles up to L = 4096 and the exact transfer formula on 21 signed matrices. The largest probe reversal residual in the recorded cases was 1.11 × 10^(−16). The one-sided five-spin maximum transport residual was 1.43 × 10^(−14). See the raw output files in records. No finite experiment can establish the uniform conjecture.

For the local verifier we ran `python -I -B <authorized verifier>/check.py submission` from the submission repository, and checked its JSON line rather than relying on process status. The official task files are access-controlled and omitted. The original units, site separation and ordered quantifiers were checked against the private challenge. This fourth draft is a local research snapshot. The previous manuscript and the earlier checker output remain in the separate third draft.

## Revision 4

The broad intuition that a physical insertion has better thermal moments than an arbitrary input can be made quantitative. The original Hamiltonian is kept throughout Section 14. A Neumann series for the Gram inverse after interpolation gives stability under the orthogonal projections. Subtracting both means of the direct bonds leaves a Hilbert–Schmidt coefficient bound on inputs with a thermal moment. A separate right-field transport is needed. Ordering the two energy bands permits the conversion to the symmetric norm without losing a fractional power. This route gives the same time windows with an explicit decay estimate.

An attempt to propagate the improved one-step power directly fails because the small projected components can have a growing ratio of their weighted and ordinary norms. Proposition 21 tests a continuum of moment sizes. Theorem 23 constructs a different, fully abstract obstruction. Truncated shifts with amplitudes l^(−1−s) have a drift proportional to the sum of l^(−s). A cutoff at log₂ N permits the weighted short-time estimate, while a broad packet attains exactly the two velocity orders. An endpoint refinement allows rank-one cuts. This rules out a deduction using only those hypotheses. It leaves open properties specific to spin systems.

A separate positive result uses exact local charges. Fixing all sectors, including the probes, would discard the off-diagonal probe matrix elements. Theorem 22 leaves two cells free. This reduces all remaining slow connected bonds to two stars. The numerical comparison uses the true conditional partition functions, with equal weights as a negative control.

The three additional checks in checks/moments.py, checks/sectors.py and checks/walk.py produced records/moments.txt, records/sectors.txt and records/walk.txt. The finite calculations include 120 magnetization bands, 20,000 additive error budgets, 36 thermal sector comparisons and 15 packet evolutions. The new [Moment.lean](formal/Moment.lean) formalizes the scalar error estimate, full abstract induction for (18) under the split and profile hypotheses and the frequency ordering inequality. Its [axiom audit](records/moment.txt) is separate from the two earlier modules.
