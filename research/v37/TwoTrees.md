# Late survival on two adaptive projection trees

Addendum to [note 37](output/pdf/rare-histories-v37.pdf) · Zongzheng Zhang · Tsinghua University · 21 December 2026

## The question

A local comparison in the propagation argument starts with an input of squared norm $P_i$ that can already be very small. A subsequent selected path need only retain a fraction $T^{-40}$ of $P_i$. Equation (31) in the note bounds one such input. Here we bound **all problematic inputs together**, even when each can choose a different continuation, different times and its own magnetic window. A second, independent tree starting from a common terminal direction allows a coherent estimate on the original inputs before those continuations.

This argument uses Theorem 5 of note 37. It does not use the crossing estimates, the separation hypothesis (23), or the shared schedule of Theorem 10.

## A. Bad inputs with independently chosen continuations

Start with the true single-site input of note 37. Take a finite adaptive tree of true rotations and binary dressed tests. At each vertex designate one child as the default. A deviation takes the other child. Stop on a set of distinct vertices, no one an ancestor of another. Write $Y_i$ for the resulting vectors and $P_i=\|Y_i\|_2^2$. Each selected vertex is at depth at most $m$ and uses at most $k$ deviations. Rotations have no depth cost. The rest of the tree can be pruned or completed with unselected leaves.

Call a vertex bad if $P_i>0$ and **there exists** a continuation of that vertex, with at most $l$ more tests, ending at $X_i$ and a row detector $F_i$ as in (4), such that

$$
 \|X_i\|_2^2\ge sP_i,\qquad
 \|F_i^{1/2}X_i\|_2^2\ge a^2\|X_i\|_2^2,\qquad
 \operatorname{tr}(\Gamma\,\operatorname{supp}F_i)\le e^{-D}.
$$

Use $0<s,a\le1$ and $D>0$ common to the comparisons. We may choose one of the two physical orientations at each vertex by dividing the vertices into two sets and applying the argument to each set.

**Claim A.** There are uniform positive constants $c_0,c,C$ such that if $\sqrt{mk}\le c_0 D$, then

$$
 P_{\rm bad}=\sum_{i\ {\rm bad}}P_i
 \le \frac{C}{s a^2}\exp\!\left[-c\min\left\{D,\frac{D^2}{1+m+l}\right\}\right]. \tag{A1}
$$

Neither the number of candidate continuations per vertex nor the number of selected vertices appears in this estimate.

**Proof.** Pick a single successful continuation at each bad vertex. Attach its chosen path, including its rejected siblings as unselected leaves. This is a legitimate adaptive tree because the vertices are disjoint in the tree order. Put $q_i=\|F_i^{1/2}X_i\|_2^2$, $q=\sum q_i$. Assume $q>0$ and assign mass $\pi_i=q_i/q$ to the corresponding terminal leaves, zero elsewhere.

At every added vertex only one child has positive mass. Thus the added tests incur **zero** cost in $G$ of (14), even if every test on a continuation takes the complement. On the original tree let $u_v$ and $v_v$ be the default and deviation child masses in this conditional law. Summing over vertices counts average numbers of the two choices. Hence

$$
 G=\sum_v\sqrt{u_v v_v}\le\sqrt{\left(\sum_v u_v\right)
                         \left(\sum_v v_v\right)}\le\sqrt{mk},
 \qquad M\le m+l.
$$

Equation (17) now gives, for all sufficiently small $p>0$,

$$
 \tfrac12\log(1/q)\ge pD-C_1p(1+\sqrt{mk})-C_2p^2(m+l).
$$

Choose $c_0$ sufficiently small. At large $D$ take $p$ a small constant times $\min(1,D/(1+m+l))$. At bounded $D$ use $P_{\rm bad}\le1$ and enlarge $C$. Since $q\ge sa^2 P_{\rm bad}$, (A1) follows. The argument uses only one successful continuation per input. There is no simultaneous monitoring or probabilistic independence assumption.

The proof also works with a bound on $G$ in the detected law directly. In particular a sequence of tests stopped at the first nondefault outcome has $k=1$ with the continuing outcome as default. At depth $m=0$ one takes the root itself.

## B. A coherent estimate before the local comparisons

Independently start with a unit terminal vector $e$ and grow an adaptive tree in the reverse direction, using adjoint rotations and orthogonal tests. Take any disjoint set of stopping vertices $W_j$. By Pythagoras $\sum_j\|W_j\|_2^2\le1$. There is no depth constraint on this second tree. Both families may undergo separate Hilbert contractions at their stopping vertices before pairing, with the forward badness test always made on the original $Y_i$.

**Claim B.** Form the matrix $B_{ji}=\langle W_j,Y_i\rangle$ on bad columns only. Then

$$
 \|B\|_1\le\sqrt{P_{\rm bad}},\qquad
 \left|\sum_{j,i}\overline{K_{ji}}\,B_{ji}\right|
       \le \|K\|_{\rm op}\sqrt{P_{\rm bad}}. \tag{A2}
$$

The first norm is the sum of singular values. In particular any matching with no repeated row or column has **sum of absolute amplitudes** at most $\sqrt{P_{\rm bad}}$. This applies directly to the original signals even though the probes used to recognize them may be different and may occur much later.

**Proof.** Write the vectors as columns of maps $W,Y$ into the common Hilbert space. Then $B=W^*Y$ and $\|W^*Y\|_1\le\|W\|_2\|Y\|_2$ by Schatten Hölder. Use trace duality for the second assertion. For a matching choose a partial permutation with the phases of its entries aligned to the overlaps.

A useful extension allows a sum over several such representations, with different trees. The cost is the sum of the operator norms of the coefficient matrices times the respective square root bounds. A matrix filled with ones can have large operator norm. Treating it as a matching would be incorrect.

## C. Repeated requests on one tree

There is a weighted version that allows ancestors to be requested along with descendants. Index a finite list of requests by $i$, with repetitions allowed. Assign nonnegative weights $w_i$ and suppose the sum of weights along any root-to-leaf path is at most $H$. Require the depth, deviation and continuation hypotheses of Claim A for each requested vertex. Write $B_*$ for the right hand side of (A1). Then

$
              \sum_{i\ {\rm bad}} w_i P_i\le H B_* . \tag{A3}
$

To prove this, place the requests at each vertex consecutively on a real interval starting at the sum of all weights at strict ancestors. Give each request length $w_i$ and use half-open intervals. All intervals lie in $[0,H)$. At any real coordinate the active requests lie on disjoint vertices in the tree order, even when a vertex is repeated. Apply (A1) and integrate. With each distinct vertex used at most once and unit weights one may always take $H=m+1$. This bound is independent of the width of the tree.

On a reverse tree with weights $u_j$ and analogous bound $H'$ the same proof gives $\sum u_j\|W_j\|_2^2\le H'$. Thus on bad columns

$
  \left\|\big(\sqrt{u_j w_i}\langle W_j,Y_i\rangle\big)_{ji}\right\|_1
                         \le\sqrt{H H' B_*}. \tag{A4}
$

This follows by scaling the two column maps in Claim B. Any response whose coefficients factor as $\sqrt{u_j w_i}\,\overline{K_{ji}}$ costs at most $\|K\|_{\rm op}\sqrt{HH' B_*}$. Thus reuse on one tree is affordable if these factors grow only polynomially in the local scale in Section E. The construction needs a common choice of test and rotation at each vertex. Alternative experiments at the same vertex that are not its two complementary outcomes cannot be treated as children of that vertex for free.

## D. Exact expansion between two moving boundaries

Work in the interaction picture of a fixed list of real times. Conjugate both dressed tests at time $i$ back to a common origin by the same true rotation. Write them as $P_i$ at the earlier spatial cut and $S_i$ at the later cut. No nesting is assumed. Denote the initial vector by $Z$ and pull the terminal direction back to $e$ by the free rotation. We require $\|e\|_2\le1$. An initial projection can be counted in the forward history and a final projection can be included in $e$.

For $1\le i\le m$ define

$$
 L_0=Z,\quad L_i=P_i L_{i-1},\quad Y_i=(1-P_i)L_{i-1},
$$

$$
 R_{m+1}=e,\quad R_i=(1-S_i)R_{i+1},\quad W_i=S_i R_{i+1}.
$$

These are opposite sequences stopped at their first exceptional result. The $Y_i$ and $W_i$ separately satisfy the mass bounds used above. To apply Claim A, rotate each $Y_i$ to its physical time before choosing its local continuation. Equivalently include this rotation in the continuation.

The **exact** signed identity is

$$
\begin{aligned}
 \langle e,Z\rangle
 &=\langle e,L_m\rangle+\sum_i\langle R_i,Y_i\rangle\\
 &\quad+\sum_i\langle W_i,Y_i\rangle
              +\sum_{i<j}\langle W_j,Y_i\rangle . \tag{A5}
\end{aligned}
$$

Indeed $Z=L_m+\sum_iY_i$ and $e=R_i+\sum_{j\ge i}W_j$. In the diagonal term the local product is precisely $S_i(1-P_i)$, as in the middle of [note 32, Section 3](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/85999d79f0b504400a5f8aff84574dfab372d239/research/v32/output/pdf/separated-senders-v32.pdf). The second term uses $(1-S_i)(1-P_i)$, including the static correction $-(1-S_i)P_i$. The last sum retains the interference between different indices.

For the subset $I$ of bad exits the diagonal sum of absolute values is at most $\sqrt{P_{\rm bad}}$ by (A2). The off-diagonal contribution obeys

$$
 \sum_{i\in I}\left|\sum_{j>i}\langle W_j,Y_i\rangle\right|
 \le 2\sqrt{|I| P_{\rm bad}},
$$

because $\sum_{j>i}W_j=e-R_{i+1}$. The second term in (A5) costs at most $\sqrt{|I|P_{\rm bad}}$ on $I$. If the three terms are kept together the bound is simply $\sqrt{|I|P_{\rm bad}}$ by testing against $e$. These bounds preserve the actual signs within each future sum. In particular they do not convert the different-index terms to an orthogonal sum of squared norms.

## E. What the estimate excludes

For the saturated chain of Section 7 take $T=2^j$, $s=T^{-40}$, $a=\eta_j$ and $D=c'K T\eta_j^2$ with fixed sufficiently large $K$. Any large normalized score in that section supplies a detector in Claim A. Suppose $m+l\le T^{2-\delta}$ for fixed $\delta>0$. For first exits the condition $\sqrt{m}\le c_0D$ then holds at all large heights. The minimum in (A1) grows faster than $\log T$. Consequently the **joint mass of all such problematic parents**, and their entire contribution in (A5), are smaller than any fixed inverse power of $T$. No lower bound on the mass of any parent was used. This remains true for a polynomial number of these expansions. More generally (A1) and (A2) apply to adaptive trees with $\sqrt{mk}\le c_0D$ and polynomially bounded coefficient norm.

This addresses local survival for a class of comparisons whose forward inputs occur at disjoint stopping vertices. A single small input can still give a large *conditional* signal. In the full recursive estimate a long first-half call can reuse the original parent and another call can use a descendant. Reuse within a single compatible tree is covered by Section C. Different comparison calls can also require different tests at the very same input. The total number of separate trees and the depth from the physical root may depend on a much larger root time. No bound on these quantities in terms of the local scale alone is proved here. The good columns still require a propagation estimate. A fixed-speed theorem does not follow.

## Checks

[Code](checks/frontiers.py) · [128 rows](records/frontiers.csv). Two independently generated trees use different tests and durations. The tests include choosing a separate three-step continuation at every selected vertex, retaining the longer child at each step, so $s=1/8$. Random row projections with $a=0.2$ test the algebra of the detection budget. These finite examples do not simulate a uniform large-deviation constant. A separate scalar check covers weighted interval packing with repeated requests. The interaction-picture calculation compares (A5) with the direct amplitude and with the full double sum. The addendum is an analytical argument and has not been formalized in Lean.
