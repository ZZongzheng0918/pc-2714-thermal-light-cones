# PC-2714 progress since note 24

Zongzheng Zhang · Tsinghua University · 27 December 2026

[Original discussion #935](https://github.com/OpenRSI-Foundation/physics-commons/issues/935) · [General proof](v64/output/pdf/velocity-v64.pdf) · [Latest endpoint analysis](v86/output/pdf/velocity-v86.pdf) · [中文导读](v86/ProofGuide.md)

**Partial results for review.** The strongest improvement for the general problem is the time window at the critical exponent. The most recent work explains why an approach based on cancellation across an entire chain still needs the exact initial site. The unrestricted linear window for $2<\alpha\le5/2$ remains open in these manuscripts.

## What changed for general chains

For two single-site contractions $A,B$ at distance $r$, Theorem 1 of [note 64](v64/output/pdf/velocity-v64.pdf) gives

$$
\left\|\gamma^{1/4}[\tau_t A,B]\gamma^{1/4}\right\|_2
\le C r^{-\zeta},\qquad |t|\le c r/L(r).
$$

Here $\gamma$ is the normalized Gibbs state. The statement allows bounded local dimension and one-site terms, two-site terms bounded by $J|i-j|^{-\alpha}$, and any fixed $\beta>0$. The constants are uniform in chain size, allowed couplings and probes. The table compares asymptotic divisors up to fixed constants. Write $D=\log(e+r)$ and $B=1+\log D$.

| Decay | Divisor in the original issue | Divisor in the consolidated manuscript |
| --- | --- | --- |
| $5/2<\alpha<3$ | $1$ | $1$ |
| $\alpha=5/2$ | $B$ | $B^\kappa$ for every fixed $\kappa>0$ |
| $2<\alpha<5/2$ | $D^{5/2-\alpha}$ | $D^\theta$ for each $\theta>\theta_*(\alpha)$ in Eq. (1) |

For example, at $\alpha=9/4$ the earlier exponent was $1/4$. The new strict threshold is $5/29$, so $7/40$ is admissible. At $\alpha=7/3$ the strict threshold is $1/10$. Constants may depend on the chosen exponent. Sending $\kappa$ to zero cannot produce a linear window with a fixed prefactor.

[Note 36](v36/output/pdf/small-powers-v36.pdf) develops the endpoint iteration. [Note 57](v57/output/pdf/velocity-v57.pdf) estimates transport of one-sided relative entropy. The consolidated argument in [note 64, Sections 1–15](v64/output/pdf/velocity-v64.pdf) includes both developments, so readers need not reconstruct the proof from the intervening notes. Its [audit](v64/Audit.md) describes the internal checks.

## Why the exact source matters

The latest test case is an Ising chain with every bond equal to $J_0 |i-j|^{-5/2}$ and a uniform transverse field $h>0$. The new estimates in [note 86](v86/output/pdf/velocity-v86.pdf) assume sufficiently small fixed positive inverse temperature.

**Can the contributions cancel once every cut and length is included?** For a Hermitian observable $F$, let $q_i(F)$ be the squared norm of its projection onto the first $i$ sites in the real Gibbs inner product. Note 86, Theorem 1 and Sections 8–9, study the signed difference

$$
S_{t_0}(F)=\sum_{i=1}^{n-1}
\left[q_i(\tau_{-t_0}F)-q_i(\tau_{t_0}F)\right].
$$

For a fixed short interval and $0<h<J_0$, the worst magnitude over odd Hermitian unitaries with fixed analytic norm bounds is of order $\sqrt{1+\log\log(e^e+n)}$ along a sequence of volumes. The lower construction includes every cut and width. Even a perturbation of a Pauli that tends to zero in that norm can retain a growing displacement. These preparations store distant information before evolution starts. This example concerns the prefix statistic and leaves the physical one-site commutator question open.

**What is special about starting on one site?** Theorem 6 bounds weak components and strong components that still lay within an earlier prefix. For the measurement tree used in the propagation argument, [note 83](v83/output/pdf/velocity-v83.pdf) tests delayed responses, [note 84](v84/output/pdf/velocity-v84.pdf) compares them with interval means, and [note 85, Theorem 5](v85/output/pdf/velocity-v85.pdf) isolates a conditional cost shared by the time subdivisions. The projections in this tree differ from the ones defining $q_i$.

[Note 86, pp. 11–17](v86/output/pdf/velocity-v86.pdf) tests this common cost against a single final amplitude. With the exact source, the proof bounds the total squared injection over a macroscopic family of cuts. Theorem 9 shows that one may discard a time interval of length $n^\delta$ at each end of the departure history with negligible error in the test. Theorem 10 removes short delays and frequencies away from resonance in a frame evolving with the compressed Hamiltonian.

## Remaining estimate and checks

In the hypothetical fast sequence $p$ is an averaged tail probability, $w$ is distance divided by time and $pw\to\infty$. The squared interval mean satisfies $D_T\ge cpw^2$. Equations (30)–(31) reduce the test to a signed sum of matching modes with $\mathcal J(\eta)=D_T+o(D_T)$. A uniform estimate $\mathcal J(\eta)\le C/p$ would contradict this premise. The open question is whether the shared initial site and the common Hamiltonian prevent the near-resonant terms from adding coherently. This reduction concerns the specified model and temperature regime.

The [reproduction instructions](v86/README.md), [audit](v86/Audit.md), [finite calculations](v86/iteration-summary.csv) and [17 auxiliary Lean proofs](v86/formal/Pair86.lean) distinguish the numerical and formal checks from the analytical arguments. The official checker target remains unproved. The [earlier AI-checked decision](https://github.com/OpenRSI-Foundation/physics-commons/issues/935#issuecomment-7708531748) applies to the original entry. The additional manuscripts are offered as ongoing work.
