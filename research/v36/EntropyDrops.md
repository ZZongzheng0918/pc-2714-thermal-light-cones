# Can exact entropy drops remove the remaining loss?

Zongzheng Zhang · Tsinghua University · Addendum to [note 36](output/pdf/small-powers-v36.pdf) · 21 December 2026

The signed estimates in Sections 9 and 10 retain the history of the state. Could one dispense with that history by using the exact drop in suffix relative entropy at each length scale? The calculation below rules out one natural form of that strategy, even in linear response about thermal equilibrium. It uses the three-region geometry of [note 15, Sections 4 and 9](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/34995c8cbf43ea9acb771ccdf990696eb901c502/research/v15/output/pdf/moving-cuts-v15.pdf) with a different input.

## Statement

Let $\Gamma$ be the full Gibbs density, $\rho(t)=e^{itH}\rho(0)e^{-itH}$ and

$$
d_x(t)=D(\rho(t)_{>x}\Vert\Gamma_{>x}).
$$

Here the reference is the **actual marginal** of the full Gibbs state. In the main note the isolated Hamiltonian convention is useful for other estimates. Here the exact marginal makes each difference $d_a-d_b$ nonnegative for $a\le b$ by data processing. Clip cuts at the chain ends. All logarithms are natural.

**Proposition.** At $\alpha=5/2$, for any fixed $\beta>0$, there is no finite $C$ and nonnegative sequence $a_\ell\to0$ on dyadic lengths for which

$$
d_x(t)-d_x(0)
\le C \int_0^t\sum_{\ell=1,2,4,\ldots}
  \frac{a_\ell}{\ell}\bigl[d_{x-\ell}(s)-d_{x+\ell}(s)\bigr]\,ds
\tag{A1}
$$

holds for every chain of strength $J=1$, every cut, every $t\ge0$ and all inputs satisfying $(1-\delta)\Gamma\le \rho(0)\le(1+\delta)\Gamma$, even for any prescribed $0<\delta<1/2$. The example has both outer block marginals exactly at equilibrium at time zero. The left side is a signed net change. The same obstruction applies to an instantaneous estimate that would imply (A1) by integration. In particular, a summable nonnegative sequence is impossible in (A1).

## An input with no initial marginal signal

Take three successive blocks of $L$ qubits apiece, left, middle and right. The middle is idle. Write $M_A,M_B$ for the sums of Pauli $Z$ on the left and right blocks. Set

$$
 g=3^{-5/2},\qquad H=gL^{-5/2} M_A M_B,\qquad
 \Gamma=\exp(-\beta H)/Z_{\rm th}.
$$

Every active bond has length less than $3L$ and hence satisfies the bound. Let $u,v$ be the all-up and all-down vectors on the right, with $Y=i(|u\rangle\langle v|-|v\rangle\langle u|)$. Fix $0<\theta\le 1/2$, $C_0=e^{\beta g}$ and $0<\epsilon\le\delta/C_0$. For each left string $z$ let $m_z$ be its magnetization, $y_z=\theta m_z/\sqrt L$. Put

$$
 \rho(0)=\Gamma+\frac{\epsilon}{Z_{\rm th}}
 \sum_z\sin(y_z)|z\rangle\langle z|\otimes I_{\rm middle}\otimes Y.
 \tag{A2}
$$

The trace is one. Since $\|H\|\le g/\sqrt L$, the operator added before division by $Z_{\rm th}$ has norm at most $\epsilon$ and the required relative order bound follows. It persists at every time by unitarity and stationarity of $\Gamma$. The left marginal of the perturbation vanishes by tracelessness of $Y$. The right one vanishes by pairing $z$ with its spin reversal.

Let $\mathbb E$ be the uniform average over left strings. At $t_L=\theta L/(2g)$ the $uv$ entry in each sector is multiplied by $\exp(iy_z)$. Thus its perturbation after tracing the left block is proportional to

$$
 \mathbb E[i\sin(y_z)e^{iy_z}]=-S_L,\qquad
 S_L=\mathbb E\sin^2(y_z)=\frac{1-\cos(2\theta/\sqrt L)^L}{2}
 \longrightarrow\frac{1-e^{-2\theta^2}}2>0 .
 \tag{A3}
$$

This effect uses a phase already encoded in the initial correlation. No marginal excitation on the right is required.

## The measured fraction of the total cost

Write $x_z=\beta g m_z/L^{3/2}$, $\mu=\mathbb E\cosh x_z$, $\bar Z=2^{-3L}Z_{\rm th}$. For positive matrices of equal trace let $h(A,B)=\operatorname{tr}A(\log A-\log B)$. On the two right vectors the unnormalized block is

$$
 G_z=\operatorname{diag}(e^{-x_z},e^{x_z}),\qquad
 R_z=G_z+\epsilon\sin(y_z)Y .
$$

Outside these two vectors all entries are unchanged. Define $D_{\rm tot}=D(\rho(0)\Vert\Gamma)$, which is conserved. For any cut $x$ in the idle region the two quantities obey the exact formulas

$$
 2^L\bar Z D_{\rm tot}=\mathbb E h(R_z,G_z),\qquad
 2^L\bar Z d_x(t_L)=h(\mu I_2-\epsilon S_L X,\mu I_2),
 \tag{A4}
$$

where $X=|u\rangle\langle v|+|v\rangle\langle u|$. The factor $2^L\bar Z$ follows by summing the identical middle sectors and averaging over left strings.

All matrices on each straight segment in (A4) have spectrum in $[1/(2C_0),2C_0]$. The second differential of $\operatorname{tr}A\log A$ in direction $K$ is the sum of $|K_{ij}|^2$ times the divided differences of $\log$ in an eigenbasis of $A$. These coefficients are between $1/(2C_0)$ and $2C_0$, including at coincident eigenvalues. Integrating the Taylor remainder and using equal traces therefore gives

$$
 \frac{\operatorname{tr}K^2}{4C_0}
 \le h(A+K,A)\le C_0\operatorname{tr}K^2 .
$$

Since $\operatorname{tr}Y^2=\operatorname{tr}X^2=2$ on the two-dimensional space, it follows that

$$
  d_x(0)=0,\qquad \frac{d_x(t_L)}{D_{\rm tot}}\ge \frac{S_L}{4C_0^2}.
 \tag{A5}
$$

The absolute total cost is of order $\epsilon^2 2^{-L}$ for fixed $\beta,\theta$. The fraction in (A5) remains positive even when $\epsilon$ is arbitrarily small. More precisely, letting $\epsilon\to0$ first at each $L$, the ratio tends to $S_L^2/(\mu\,\mathbb E[\sin^2(y_z)x_z/\sinh x_z])$ with the continuous convention at zero. As $L$ increases, $\sup_z|x_z|\to0$, so the subsequent limit is $(1-e^{-2\theta^2})/2$.

## Why the dyadic sum fails

Take $L\ge2$ dyadic and $x=3L/2$. For every time, all suffix divergences with cuts in $[L,2L]$ are identical, because any remaining middle spins factor out in both states. All terms of (A1) with $\ell\le L/2$ vanish exactly. For each remaining term the drop is at most $D_{\rm tot}$ by data processing. At $t=t_L$ the right side divided by $D_{\rm tot}$ is bounded by

$$
 C t_L \sum_{\ell\ge L,\ \mathrm{dyadic}} a_\ell/\ell
 \le (C\theta/g)\sup_{\ell\ge L}a_\ell \longrightarrow 0 .
$$

This contradicts (A5) and proves the proposition. The argument also works with an added remainder $o(D_{\rm tot})$ on this family. An additive budget larger than the exponentially small total cost could absorb the example.

**Scope.** This is a counterexample to (A1) only. The coherences in (A2) correlate distant regions in advance. No representation as a single-site initial observable or a dressed-prefix history is asserted. The example has commuting interactions and no transverse field. It leaves the physical linear-cone question and the special saturated noncommuting model open. It suggests retaining either a controlled additive tolerance or restrictions inherited from the true initial history.

[Independent check](checks/drop.py) · [104 parameter choices](records/drop.csv). The check uses the block formulas through $L=2048$. For the 32 cases with $1\le L\le4$ it also builds the density matrix on the two active blocks, propagates all entries, checks both initial marginals and computes the entropies from full diagonalization. The script stores scaled entropies as in (A4). A value of $-1$ in the last column marks rows without direct diagonalization.

OpenAI Codex assisted with the analysis, writing and verification.
