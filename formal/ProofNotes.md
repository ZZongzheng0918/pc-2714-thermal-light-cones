# A uniform polynomial window and a conditional linear window for PC-2714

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

## 4. Exact status of the linear-window argument

[upper_of_affine](src/Affine.lean.inc) has two outstanding mathematical inputs in its premise.

1. Produce a common integrable kernel and the two ODE solutions above, including the terminal Gibbs congruence for each relevant cut.
2. For the associated orthogonal projections onto the dressed subspaces, prove the volume-uniform inequality
   $$
   \|(1-P_j)\mathcal U_H(t) P_i\|\leq C(1+j-i)^{3/2-\alpha}
   \quad (i\leq j,\ |t|\leq 1).
   $$

Here $\mathcal U_H$ acts by conjugation on the Hilbert–Schmidt space. The estimates of Section 1 control ordinary local observables and do not establish this stronger operator bound over all dressed input vectors. Under both inputs, and only for $\alpha>5/2$, the verified reduction interpolates the integer cuts, iterates the unit-time estimate, and recovers the requested physical window. The formal certificate contains no proof of the premise itself.
