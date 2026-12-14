# Exact Gibbs transport and a single-site criterion for PC-2714

This note maps the new Lean declarations to the argument. It makes no priority claim. The earlier [research manuscript](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/e1c84f3b3f34edfd4527333595d9024ce6f880e6/submission/thermal-cuts-v4.pdf) motivates the cut construction. The new reduction uses Gaussian frequency filtering on the decoupled side and transports both resulting probes. All operator norms below are spectral norms unless a Hilbert–Schmidt norm is specified.

## 1. A bound for the entire registered class

Let $H$ be a Hamiltonian allowed by the task, and let the probes $A,B$ be at distinct sites at distance $r$. Write $\tau_t$ for the Heisenberg evolution and put

$$
S_p=\sum_{l=1}^{\infty}l^{1-p},\qquad v=4eJS_\alpha.
$$

For $2<\gamma\leq\alpha$, integers $m\geq0$ and $w\geq1$ with $mw<r$, [mesh_bound](src/Mesh.lean.inc) gives

$$
\|[\tau_t(A),B]\|
\leq 4(m+1)J S_\gamma w^{\gamma-\alpha}|t|
+2\exp(v|t|-m-1).
$$

The normalized thermal Frobenius norm of the same commutator obeys this estimate by [thermal_le](src/Spin.lean.inc). The proof works for both probe orderings and either sign of time.

**Counting.** Symmetrize each summand before cutting. This preserves the sum, support and norm bounds because $H$ is Hermitian. For an edge crossing a specified cut, record the length and the displacement of the right endpoint from the cut. This map is injective, with at most $l$ slots at length $l$. Hence the total crossing cost is bounded by $JS_\alpha$. The convention at $l=0$ in the Lean series contributes zero for $p>2$. See [edge_mass and edge_norm](src/CutCost.lean.inc).

**Truncation.** Put $m+1$ nested cuts between the probes, separated by $w$. Discard an edge if it crosses a selected cut and has length at least $w$. An edge meeting several cuts can be charged several times in the upper bound. Its norm costs at most $Jw^{\gamma-\alpha}l^{-\gamma}$ at each cut. Thus the difference of generators has norm at most $(m+1)J S_\gamma w^{\gamma-\alpha}$. The [Duhamel comparison](src/Hub.lean.inc) and the commutator with $B$ cost a further factor $4|t|$.

**Remaining interactions.** Let $X_j,Y_j$ denote the parts of the trimmed generator on the two sides of cut $j$, and $K_j$ the crossing operator. End with the empty right set at $m+1$. The exact identity

$$
X_{j+1}=X_j+(K_j-K_{j+1})+(Y_j-Y_{j+1})
$$

has connector norm at most $2JS_\alpha$. The last difference commutes with the existing left algebra. The next connector misses the left algebra of cut $j$ because edges spanning the buffer have been removed. [mesh_layers](src/Buffers.lean.inc) verifies these statements, so the [continuous-time layer estimate](src/Layers.lean.inc) applies.

**Choice of scales.** For $s=\alpha-\gamma>0$, one can choose $m$ of order $1+|t|$ and $w$ of order $(1+|t|)^{2/s}$ with constants depending only on fixed parameters and the requested tolerance. The rounded choices in [mesh_scales](src/Power.lean.inc) keep the sum of the two errors below that tolerance. A uniform short-time estimate covers the remaining distances. Consequently a single $c>0$ works for $|t|\leq c\,r^{s/(s+2)}$ on every allowed finite chain. The constants depend on $\gamma$. Sending $\gamma$ to 2 inside the conclusion would require an additional estimate.

## 2. Remote cut generators

Let $D_0$ be obtained by deleting the bonds across a straight cut, and $K=H-D_0$. The operator estimate in Section 1 also handles two-site probes on the same exterior half-chain. For a remote single-site observable $A$ and a crossing edge of length $l$, either the edge is long, in which case its norm gives a small coefficient times $Jl^{-\gamma}$, or both endpoints lie in a common exterior half-chain. The latter case uses the homogeneous mesh estimate. Summing in $l$ gives [crossing_locality](src/Average.lean.inc) uniformly over compact time intervals, even when the evolution uses a different admissible Hamiltonian $D$.

For any one fixed integrable kernel $f$ let

$$
\Phi_D(K)=\int_{\mathbb R} f(t)\tau_t^D(K)\,dt.
$$

The bound $\|[A,\tau_t^D(K)]\|\leq2JS_\alpha$ controls the tails of this integral. Dominated convergence and the compact-time result imply that $\|[A,\Phi_D(K)]\|$ tends uniformly to zero with the distance from the cut. No moment assumptions on $f$ enter this implication.

Consider the affine interpolation $D(u)=D_0+uK$ and write $G(u)=\Phi_{D(u)}(K)$. The code checks admissibility of the interpolation. Given differentiable solutions of

$$
S'=GS,\qquad T'=-TG,\qquad S(0)=T(0)=I,
$$

one has $TS=ST=I$ and $\|S(u)\|,\|T(u)\|\leq b$ for $0\leq u\leq1$, where $b=\exp(1+JS_\alpha\|f\|_1)$. Differentiating $TAS$ gives $T[A,G]S$, so $\|[A,S(1)]\|$ tends uniformly to zero. See [path_locality](src/Path.lean.inc) and [flow_growth](src/FlowBounds.lean.inc).

## 3. An exact output test

Write $\Omega_D=\rho_D^{1/2}$. For a prescribed $\sigma>0$ use the filters

$$
B_h=\frac{1}{\sqrt{\pi}}\int_{\mathbb R}
 e^{-t^2+h^2-2iht}\,\tau_{\sigma t}^{D_0}(B)\,dt.
$$

With $h=\beta/(2\sigma)$ put $F=B_0$ and $G=B_h$. At energy difference $\Delta$ the two multipliers are $e^{-\sigma^2\Delta^2/4}$ and $e^{-\sigma^2\Delta^2/4+\beta\Delta/2}$. The exact equality $F\Omega_{D_0}=\Omega_{D_0}G$ follows, with $\|F\|\leq1$, $\|G\|\leq e^{h^2}$. The approximation error satisfies

$$
\|B-F\|\leq \sigma\|[D_0,B]\|
\frac{\int_{\mathbb R}|t|e^{-t^2}\,dt}{\sqrt{\pi}}.
$$

The [Gaussian calculation](src/Gaussian.lean.inc) and the incident commutator bound make this uniform in the volume. The norm of the second filter can be large, so the width must be fixed before choosing the threshold distance.

Suppose the transport at $u=1$ satisfies $\Omega_H=zS\Omega_{D_0}S^*$ with $z\ne0$. Write $R=zS^*$ and $U=R^{-1}$. On nonzero Gibbs vectors the two Hilbert–Schmidt normalizations imply $|z|,|z|^{-1}\leq b^2$. The code handles the degenerate zero-vector case separately. Put $\widetilde F=SFT$ and $\widetilde G=UGR$. Then

$$
\widetilde F\Omega_H=\Omega_H\widetilde G,\qquad
\|B-\widetilde F\|\leq(\|[B,S]\|+b\|B-F\|)b.
$$

At a cut with the probe on its right, a left-algebra element $Y$ commutes with the decoupled probe orbit and hence with $F$. Every dressed vector $Z=SYT\Omega_H$ therefore obeys $Z\widetilde G-\widetilde F Z=0$. This is [chart_kill](src/Probe.lean.inc). It eliminates a separate locality estimate on each filtered operator. The error in replacing the physical probe remains in the final readout.

## 4. A universal filter and exact Gibbs transport

The [quantum belief propagation construction](https://arxiv.org/abs/0706.4094) motivates this part. The argument below uses the heat operator at inverse temperature $\beta/2$ and a generator acting on both sides. These conventions fix the factor of four in the response. We make no novelty claim for the filter.

For $\beta>0$ write $\lambda=4\pi/\beta$ and $a_k=\lambda(k+1/2)$. Use

$$
f_\beta(t)=-\sum_{k\ge0}\frac{\lambda}{\pi a_k} e^{-a_k|t|},\qquad t\ne0 .
$$

The value on the null set $\{0\}$ is immaterial. Lean's totalized sum assigns zero to a divergent series. Each positive summand has mass $2\lambda/(\pi a_k^2)$. The masses are summable by comparison with the inverse-square series. [Laplace](src/Laplace.lean.inc) and [Packets](src/Packets.lean.inc) justify integration and summation in either order, including after multiplication by the unit phase. The transform convention is $\widehat f(x)=\int f(t)e^{ixt}\,dt$.

For $z=1/2-ix/\lambda$ the paired terms of the partial fraction expansion of $\pi\cot(\pi z)$ are
$$
\frac{1}{z-(k+1)}+\frac{1}{z+k}.
$$
The finite sum differs from the standard symmetric sum over nonzero integers by $1/z-1/(z+N)$, with $N$ pairs. [HalfPole](src/HalfPole.lean.inc) keeps the boundary term through the limit. By integration on the two half-lines, each pair is $-\pi i x$ times the transform of the corresponding signed summand. Substituting $e^{2\pi i z}=-e^{\beta x/2}$ gives
$$
x(1+e^{\beta x/2})\widehat f_\beta(x)=1-e^{\beta x/2}.
$$
Dividing by $x$ away from zero and using continuity on the dense complement of zero gives the identity used by [bath_filter](src/Kernel.lean.inc) at *every* real gap,
$$
(1+e^{\beta x/2})\widehat f_\beta(x)
 =-\frac{\beta}{2}\int_0^1 e^{s\beta x/2}\,ds .
$$
In particular $\widehat f_\beta(0)=-\beta/4$, so $\|f_\beta\|_1=\beta/4$ by its sign. For $x\ne0$ the multiplier is $-\tanh(\beta x/4)/x$.

Let $E(u)=\exp[-\beta D(u)/2]$. The noncommuting divided difference proved in [Duhamel](src/Duhamel.lean.inc) is
$$
e^{X+hY}-e^X=h\int_0^1 e^{(1-s)X}Y e^{s(X+hY)}\,ds .
$$
It follows by differentiating $e^{(1-s)X}e^{s(X+hY)}$ and integrating. The integral is continuous in $h$. Substitute $X=-\beta D(u)/2$ and $Y=-\beta K/2$. In an eigenbasis of $D(u)$, the $(i,j)$ entry of $G(u)$ equals $\widehat f_\beta(E_i-E_j)K_{ij}$, where $E_i$ denotes an energy eigenvalue here. The preceding gap identity proves
$$
E'=GE+EG,\qquad G^*=G .
$$
[HeatFilter](src/HeatFilter.lean.inc) and [HeatEntries](src/HeatEntries.lean.inc) use one spectral basis at a time, so crossings and degenerate eigenvalues pose no differentiability requirement on the basis.

Dominated convergence gives continuity of $G$ on the real line. For $v'=L(t)v$, [Dyson](src/Dyson.lean.inc) constructs the iterated integrals $v_0=v(0)$, $v_{k+1}(t)=\int_0^t L(s)v_k(s)\,ds$. If $\|L\|\le M$ on $[-2,2]$, the bound $2^{-k}\|v_0\|e^{2M|t|}$ controls the terms and $M$ times this bound controls the shifted derivatives. Thus the sum solves the ODE on a neighborhood of each point of $[0,1]$. Apply the construction to left multiplication by $G$ and negative right multiplication by $G$.

Differentiating $TS$ and $TET^*$ now gives zero. The initial values imply $E(1)=S(1)E(0)S(1)^*$. Spectral positivity of the partition function for nonempty configuration space lets us restore the normalized Gibbs weights. Empty configuration space is treated separately. [affine_exists](src/Transport.lean.inc) and [common_flow](src/Gibbs.lean.inc) establish the transport for all cuts using one kernel. For straight cuts, [flow_budget](src/Gibbs.lean.inc) gives $b=\exp(1+\beta JS_\alpha/4)$ in Section 2. The former transport premise has been discharged.

## 5. Two options for the remaining propagation estimate

Throughout this section $\alpha>2$, $\beta>0$ and $J\ge0$. Choose a bond representation of $H$ as allowed in the task. In the orientation from $x$ to $y$, let $R_k$ be the region strictly beyond cut $k$. With the transport constructed above, $P_k$ projects onto the subspace
$$
\{\operatorname{vec}(S_k Y T_k \Omega_H):Y\ \text{commutes with all operators supported in }R_k\}.
$$
See [exact_segment](src/Gibbs.lean.inc). Write $Q_k=1-P_k$, and let $U(t)$ be conjugation on Hilbert–Schmidt space. No nesting of these projections is assumed.

### A. Estimates for every vector

[upper_of_step](src/Step.lean.inc) requires one uniform estimate on $M_{ij}(t)=Q_jU(t)P_i$ for $i\le j$ and $|t|\le1$,
$$
\|M_{ij}(t)\|\le C(1+j-i)^{-s}, \qquad s>1.
$$
The exponent is free. The choice $s=\alpha-3/2$ recovers the previous sufficient exponent when $\alpha>5/2$.

[upper_of_average](src/TimeAverage.lean.inc) obtains the same conclusion if the bound with constant $C$ holds separately for the two quantities
$$
\sup_{\|z\|=1}\int_{-1}^1 \|M_{ij}(u)z\|\,du,\qquad
\sup_{\|\phi\|\le1}\int_{-1}^1\|\phi M_{ij}(u)\|\,du
$$
with $\phi$ a linear functional. In the first formula an empty unit sphere imposes no tests. For $k=\lfloor(i+j)/2\rfloor$, insert $P_k+Q_k$ between the factors of $U(t-u)U(u)$. The absolute value of the resulting scalar matrix element is bounded by
$\|M_{ik}(u)z\|+\|\phi M_{kj}(t-u)\|$. Integrate over a unit interval with $u,t-u\in[-1,1]$. Duality and the two half-gap bounds give $2^{s+1}C$ as the pointwise constant. This is a reformulation up to constants. It cannot change an obstruction in the power of distance.

### B. A signed sum along a physical orbit

This alternative avoids testing every unit vector. Take $r=|x-y|$, $m=\lfloor r/4\rfloor$, $z(t)=U(t)\operatorname{vec}(A_x\Omega_H)$ for a single-site probe and $q_k(t)=\|Q_k z(t)\|_2^2$. Let $\theta$ be Mathlib's smooth transition from 0 to 1 on $[0,1]$ and set
$$
p_\delta(q)=\delta\,\theta((q-\delta^2)/(3\delta^2)),\qquad
F_\delta(t)=\sum_{m\le k<2m} p_\delta(q_k(t)).
$$
A cut contributes zero up to amplitude $\delta$ and contributes $\delta$ from amplitude $2\delta$ onwards. For every fixed $\delta>0$, a sufficient condition is a size-independent $C_\delta\ge1$ with
$$
F_\delta(t+u)-F_\delta(t)\le C_\delta\qquad (|t|\le r,\ |u|\le1).
$$
In [DriftInput](src/Drift.lean.inc) the choice of bond decomposition may depend on the Hamiltonian and $\delta$ and must work for all probe pairs on that chain. The condition allows cancellation between cuts. There is no operator norm on the entire initial subspace.

**Why it would suffice.** For the requested accuracy choose the readout approximation $\varepsilon/8$ in Section 3 and call its detector bound $N\ge1$. Set $\delta=\varepsilon/(8N)$. Uniform remote locality gives $F_\delta(0)=0$ for sufficiently large $r$. Subdivide $t$ into $\lfloor|t|\rfloor+1$ equal increments. The hypothesized inequality gives $F_\delta(t)\le C_\delta(1+|t|)$. For sufficiently large $r$ and $|t|\le \min(1,\delta/(16C_\delta))r$ this is strictly less than $m\delta$. At least one central cut then has $\|Q_kz(t)\|_2<2\delta$. Its detector annihilates $P_k$ and the commutator costs at most $2N\delta+2(\varepsilon/8)\le\varepsilon$. For the bounded set of shorter separations the existing short-time estimate suffices after reducing the speed parameter. [upper_of_drift](src/Drift.lean.inc) verifies this implication for every $\alpha>2$.

**An explicit target.** Put $\mathcal L Z=i[H,Z]$ under vectorization. [current_identity](src/Current.lean.inc) proves
$$
F_\delta'(t)=2\sum_{m\le k<2m}p_\delta'(q_k)
\operatorname{Re}\langle Q_k z(t), Q_k \mathcal L z(t)\rangle .
$$
The derivative of the weight vanishes outside $[\delta^2,4\delta^2]$. [upper_of_current](src/Current.lean.inc) shows that a uniform absolute bound on this **signed sum** for $|t|\le r+1$ suffices. Integrating a derivative bound is only one way to prove the increment bound. The reverse implication is not used.

### What is still open

There is no general proof of StepInput, TimeInput, DriftInput or CurrentInput in this package. Either route A or route B would suffice under its stated hypotheses. Only route B restricts the initial data to physical one-site orbits. The signed sum may contain a number of active cuts proportional to the system size. Bounding its summands separately by constants does not settle the estimate. A threshold on $q_k$ controls a tail mass, so many small changes of that mass can still occur inside the transition zone.

## 6. Analytical stress tests for the two routes

These calculations are separate from the Lean audit. They specialize and extend the check in Section 8 of the earlier manuscript. They do not give a counterexample to the physical light cone.

**A coherent sector.** Take two $m$-qubit blocks $A,C$ separated by $2m+1$ idle qubits, and endpoints at distance $4m$. Let $H=g S_A S_C$, $g=J(4m)^{-\alpha}$ with $J>0$, $S_B=\sum_{j\in B}Z_j$. Use the displayed bond decomposition. Cuts in the buffer delete every bond. Since $D=0$ the filter gives $S(1)=e^{-\beta H/4}$. Fix the matrix unit joining the two opposite fully polarized strings of $A$. In this sector the two dressing factors cancel, and the output cut projects the $C$ factor onto the identity line. Starting with the normalized identity on spectators and $C$ gives leakage
$$
\sqrt{1-\cos(2tgm)^{2m}}.
$$
Indeed the normalized trace of the phase on $C$ equals $\cos(2tgm)^m$. Uniformly for $1/2\le |t|\le1$, the leakage is asymptotic to $2|t|J4^{-\alpha}m^{3/2-\alpha}$, by the expansion of $\log\cos$ near zero. Thus even the averaged vector test with this fixed input cannot yield $s>1$ for $\alpha\le5/2$ **on this decomposition**. This calculation does not rule out all possible choices of bond decomposition in an existential hypothesis.

**A single-site orbit.** More generally, take any admissible decomposition into mutually commuting Hermitian terms, choose one of the central cuts and denote its crossing interaction by $V$. Deleting it leaves $D=H-V$. The generator is $-\beta V/4$, so $S=e^{-\beta V/4}$ and $T=S^{-1}$. Set $Y=\tau_t^D(A_x)$. It is supported on the input side of the cut and $SYT\Omega_H$ is an admissible comparison vector. Commutativity and Duhamel's formula give
$$
\|\tau_t^H(A_x)-Y\|\le |t|\|[V,A_x]\|,\qquad
\|Y-SYT\|\le(\beta/4)e^{\beta\|V\|/2}\|[V,A_x]\|.
$$
For the second inequality integrate the derivative of $e^{-u\beta V/4}Y e^{u\beta V/4}$ and use $\|[V,Y]\|=\|[V,A_x]\|$. Here $\|V\|\le J S_\alpha$. Only terms incident on $x$ contribute to $[V,A_x]$, so its norm is at most $2J\sum_{\ell>m}\ell^{-\alpha}$ for cuts $m\le k<2m$. Since $\|\Omega_H\|_2=1$ in nonempty dimension, it follows that
$$
\|Q_k z(t)\|_2\le
\left(|t|+(\beta/4)e^{\beta J S_\alpha/2}\right)2J\sum_{\ell>m}\ell^{-\alpha}.
$$
For $|t|\le r+1$ the right side is $O(r^{2-\alpha})$. At any fixed threshold all central cuts therefore lie on the zero plateau for all sufficiently large $r$. For bounded $r$ the score lies between $0$ and $m\delta$, which supplies a uniform increment constant. Thus the physical increment criterion survives this commuting family, including the preceding extreme sector. The original single-site light cone for commuting decompositions already has a separate [Lean proof](src/Commuting.lean.inc). Extending the increment estimate to general noncommuting chains remains open.

## Reproduction

[transport_checks.py](transport_checks.py) tests an independent Runge–Kutta integration on two noncommuting spins with a degenerate initial spectrum, compares the result to direct diagonalization and checks the opposite sign as a negative control. It also projects the coherent sector and a physical site flip separately. The initial weights differ. The former uses a dressed vector in the cut range and the latter uses $A_x\Omega_H$. A noncommuting nine-site test with four idle spins removed constructs both central cut ranges by QR factorization. At each of two times a threshold is picked to place a cut in the transition band, then held fixed in a two-sided finite difference of the score. The comparison tests the signed-current formula and does not establish uniformity in size. See the [recorded diagnostics](records/transport.txt) and the [reproduction instructions](README.md). The diagnostics are finite-size checks.
