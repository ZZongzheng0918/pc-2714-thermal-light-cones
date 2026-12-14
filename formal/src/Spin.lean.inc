open scoped BigOperators Matrix.Norms.L2Operator
open PC002714

noncomputable section
namespace SpinCut
variable {d n : ℕ} {A B H : SpinMatrix n d}
open Matrix

/-- Entrywise multiplication on disjoint supports. The only possible
    intermediate configuration is fixed separately on the two supports. -/
theorem disjoint_entry {s t : Finset (Fin n)} (h : Disjoint s t)
    (a : Matrix (s → Fin d) (s → Fin d) ℂ)
    (b : Matrix (t → Fin d) (t → Fin d) ℂ)
    (u v : Fin n → Fin d) :
    (extendByIdentity s a * extendByIdentity t b) u v =
      if ∀ i, i ∉ s → i ∉ t → u i = v i then
        a (fun i => u i.val) (fun i => v i.val) *
        b (fun i => u i.val) (fun i => v i.val) else 0 := by
  classical
  let w : Fin n → Fin d := fun i => if i ∈ s then v i else u i
  rw [Matrix.mul_apply, Finset.sum_eq_single w]
  · have left : ∀ i ∉ s, u i = w i := by intro i hi; simp [w,hi]
    have hs : (fun i : s => w i.val) = (fun i : s => v i.val) := by
      funext i; simp [w,i.property]
    have ht : (fun i : t => w i.val) = (fun i : t => u i.val) := by
      funext i
      have ni : i.val ∉ s := fun hi => Finset.disjoint_left.mp h hi i.property
      simp [w,ni]
    have cond : (∀ i ∉ t, w i = v i) ↔ ∀ i, i ∉ s → i ∉ t → u i = v i := by
      constructor
      · intro hx i hi hj
        exact (left i hi).trans (hx i hj)
      · intro hx i hj
        by_cases hi : i ∈ s
        · simp [w,hi]
        · exact (left i hi).symm.trans (hx i hi hj)
    simp only [extendByIdentity, Matrix.of_apply, ite_eq_left left, hs, ht, cond]
    split <;> simp
  · intro z _ hz
    simp only [extendByIdentity, Matrix.of_apply]
    split
    · rename_i hp
      split
      · rename_i hq
        exfalso
        apply hz
        funext i
        by_cases hi : i ∈ s
        · have hn : i ∉ t := Finset.disjoint_left.mp h hi
          simpa [w,hi] using hq i hn
        · simpa [w,hi] using (hp i hi).symm
      · exact mul_zero _
    · exact zero_mul _
  · simp

theorem disjoint_comm {s t : Finset (Fin n)}
    (ha : SupportedOn s A) (hb : SupportedOn t B) (h : Disjoint s t) :
    Commute A B := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  change _ * _ = _ * _
  ext u v : 1
  rw [disjoint_entry h, disjoint_entry h.symm]
  have he : (∀ i, i ∉ s → i ∉ t → u i = v i) ↔
      (∀ i, i ∉ t → i ∉ s → u i = v i) :=
    ⟨fun f i hj hi => f i hi hj, fun f i hi hj => f i hj hi⟩
  rw [if_congr he rfl rfl, mul_comm]

theorem different_sites {x y : Fin n} (h : x ≠ y)
    (ha : IsUnitObservable x A) (hb : IsUnitObservable y B) :
    Commute A B := disjoint_comm ha.1 hb.1 (by simp [h])
end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- A dimension-free bound for one-sided multiplication. -/
theorem tr_left (O Y : SpinMatrix n d) :
    (trace ((O*Y)ᴴ * (O*Y))).re ≤ ‖O‖^2 * (trace (Yᴴ*Y)).re := by
  have h := Matrix.le_iff.mp (CStarAlgebra.star_mul_le_algebraMap_norm_sq O)
  have p := (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same Y).trace_nonneg).1
  rw [Algebra.algebraMap_eq_smul_one, star_eq_conjTranspose, mul_sub, sub_mul,
      mul_smul_comm, mul_one, smul_mul_assoc, trace_sub, trace_smul,
      Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at p
  rw [conjTranspose_mul, ← mul_assoc, mul_assoc Yᴴ Oᴴ O]
  exact sub_nonneg.mp p

theorem tr_right (O Y : SpinMatrix n d) :
    (trace ((Y*O)ᴴ * (Y*O))).re ≤ ‖O‖^2 * (trace (Yᴴ*Y)).re := by
  have h := tr_left Oᴴ Yᴴ
  rw [← conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
      trace_mul_comm (Y*O), trace_mul_comm Y] at h
  rw [← star_eq_conjTranspose O, norm_star] at h
  exact h

/-- Arithmetic-geometric mean for left and right Gibbs weights,
    via the positive square of their difference. -/
theorem sandwich (O W : SpinMatrix n d) (hw : Wᴴ = W) :
    (trace ((W*O*W)ᴴ*(W*O*W))).re ≤
    ‖O‖^2 * (trace ((W*W)ᴴ*(W*W))).re := by
  let X := O*(W*W)
  let Y := (W*W)*O
  have h := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (X-Y)).trace_nonneg).1
  rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re] at h
  have hxy : trace (Xᴴ * Y) = trace ((W*O*W)ᴴ*(W*O*W)) := by
    dsimp [X,Y]
    simp only [conjTranspose_mul, hw, mul_assoc]
    rw [trace_mul_comm W (W * (Oᴴ * (W * (W * O))))]
    simp only [mul_assoc]
  have hyx : (trace (Yᴴ * X)).re = (trace (Xᴴ * Y)).re := by
    have h' := trace_conjTranspose (Xᴴ * Y)
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at h'
    rw [h']
    simp
  have hx : (trace (Xᴴ*X)).re ≤ _ := tr_left O (W*W)
  have hy : (trace (Yᴴ*Y)).re ≤ _ := tr_right O (W*W)
  rw [hyx, hxy] at h
  linarith

theorem quarter_exp (β : ℝ) (H : SpinMatrix n d) :
    let Q := exp ((-(β:ℂ)/4) • H)
    Q * Q * (Q * Q) = exp ((-(β:ℂ)) • H) := by
  dsimp only
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
  congr 1
  simp only [← add_smul]
  congr 1
  ring

theorem quarter_star (β : ℝ) (hh : H.IsHermitian) :
    (exp ((-(β:ℂ)/4) • H))ᴴ = exp ((-(β:ℂ)/4) • H) := by
  rw [← star_eq_conjTranspose, star_exp, star_smul, star_eq_conjTranspose H, hh.eq]
  simp

theorem quarter_normalized (β : ℝ) (hh : H.IsHermitian) :
    let W := gibbsQuarter β H
    Wᴴ = W ∧ (trace ((W*W)ᴴ*(W*W))).re ≤ 1 := by
  let Q := exp ((-(β:ℂ)/4) • H)
  let z := (trace (exp ((-(β:ℂ)) • H))).re
  let k := z ^ (-(1/4) : ℝ)
  have hq : Qᴴ = Q := quarter_star β hh
  have hn : (trace (Q*Q*(Q*Q))).re = z := by rw [show Q*Q*(Q*Q) = _ from quarter_exp β H]
  have hz : 0 ≤ z := by
    have h := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (Q*Q)).trace_nonneg).1
    rw [conjTranspose_mul,hq,hn] at h
    exact h
  have hk : k^4*z ≤ 1 := by
    unfold k
    rw [← Real.rpow_mul_natCast hz, show -(1/4:ℝ)*(↑(4:ℕ):ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
    rcases hz.eq_or_lt with h|h
    · simp [← h]
    · exact (inv_mul_cancel₀ h.ne').le
  let W := (k:ℂ) • Q
  have hW : Wᴴ = W := by unfold W; rw [conjTranspose_smul, hq]; simp
  change Wᴴ = W ∧ _
  refine ⟨hW, ?_⟩
  change (trace ((W*W)ᴴ*(W*W))).re ≤ 1
  rw [conjTranspose_mul,hW]
  have hid : W*W*(W*W) = ((k^4:ℝ):ℂ) • (Q*Q*(Q*Q)) := by
    unfold W
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_pow]
    congr 1
    ring
  rw [hid, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hn]
  exact hk

/-- The registered symmetric thermal Frobenius norm is dominated by the
    operator norm for every Hermitian Hamiltonian and every real β. -/
theorem thermal_le (β : ℝ) (hh : H.IsHermitian) (O : SpinMatrix n d) :
    thermalFrobenius β H O ≤ ‖O‖ := by
  obtain ⟨hw,hn⟩ := quarter_normalized β hh
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩
  exact (sandwich O _ hw).trans (mul_le_of_le_one_right (sq_nonneg _) hn)

end SpinCut
end

open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

theorem evolve_form (H A : SpinMatrix n d) (t : ℝ) :
    heisenberg H A t =
    exp (t • (Complex.I • H)) * A * exp (t • (-(Complex.I • H))) := by
  have h : t • (Complex.I • H) = (Complex.I * (t:ℂ)) • H := by
    rw [← smul_assoc, Complex.real_smul, mul_comm]
  rw [smul_neg,h]
  rfl

theorem skewH (hh : H.IsHermitian) :
    star (Complex.I • H) = -(Complex.I • H) := by
  rw [star_smul,star_eq_conjTranspose H,hh.eq]
  simp

theorem rotation_unitary {K : SpinMatrix n d} (h : star K = -K) (t : ℝ) :
    exp (t • K) ∈ unitary (SpinMatrix n d) := by
  rw [Unitary.mem_iff,star_exp,star_smul,h,star_trivial,smul_neg]
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • K)).neg_left,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • K)).neg_right,
      neg_add_cancel,add_neg_cancel,NormedSpace.exp_zero]
  exact ⟨rfl,rfl⟩

theorem rotation_deriv (K A : SpinMatrix n d) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • K) * A * exp (u • (-K)))
      (exp (t • K) * (K*A-A*K) * exp (t • (-K))) t := by
  have hc : Commute K (exp (t • (-K))) :=
    ((Commute.refl K).neg_right.smul_right t).exp_right
  have hi := ((hasDerivAt_exp_smul_const K t).mul_const A).mul
    (hasDerivAt_exp_smul_const (-K) t)
  have idn : exp (t • K) * K * A * exp (t • (-K)) +
      exp (t • K) * A * (exp (t • (-K)) * -K) =
      exp (t • K) * (K*A-A*K) * exp (t • (-K)) := by
    rw [mul_neg, ← hc.eq]
    noncomm_ring
  rw [← idn]
  exact hi

theorem norm_evolve_sub (hh : H.IsHermitian) (A : SpinMatrix n d) (t : ℝ) :
    ‖heisenberg H A t - A‖ ≤ ‖H*A-A*H‖ * |t| := by
  let K := Complex.I • H
  let f := fun u : ℝ => exp (u • K) * A * exp (u • (-K))
  have sk : star K = -K := skewH hh
  have sk' : star (-K) = - -K := by rw [star_neg,sk]
  have hm (u : ℝ) : ‖deriv f u‖ ≤ ‖H*A-A*H‖ := by
    change ‖deriv (fun v : ℝ => exp (v • K) * A * exp (v • (-K))) u‖ ≤ _
    rw [(rotation_deriv K A u).deriv, CStarRing.norm_mul_mem_unitary _ (rotation_unitary sk' u),
      CStarRing.norm_mem_unitary_mul _ (rotation_unitary sk u)]
    unfold K
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le (f:=f) (C:=‖H*A-A*H‖)
    (fun u _ => (rotation_deriv K A u).differentiableAt) (fun u _ => hm u)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
  rw [evolve_form]
  simpa only [f, K, zero_smul,NormedSpace.exp_zero,one_mul,mul_one,sub_zero,Real.norm_eq_abs] using hb

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

def tailSum (α : ℝ) := ∑' z : ℤ, |(z:ℝ)| ^ (-α)

theorem sum_power {α : ℝ} (ha : 1 < α) (x : Fin n) :
    ∑ i : Fin n, (siteDistance x i) ^ (-α) ≤ tailSum α := by
  let f : ℤ → ℝ := fun z => |(z:ℝ)| ^ (-α)
  let g : Fin n → ℤ := fun i => (x.val:ℤ) - (i.val:ℤ)
  have hi : Function.Injective g := by intro i j h; unfold g at h; omega
  have hf : Summable f := by
    have hn := Real.summable_nat_rpow.mpr (show -α < -1 by linarith)
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [f] using hn
  have he (i : Fin n) : siteDistance x i ^ (-α) = f (g i) := by
    simp [siteDistance,f,g]
  simp_rw [he]
  rw [← Finset.sum_image hi.injOn]
  exact hf.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)

theorem dist_symm (x y : Fin n) : siteDistance x y = siteDistance y x :=
  abs_sub_comm _ _

theorem comm_estimate (D A : SpinMatrix n d) (ha : ‖A‖ = 1) :
    ‖D*A-A*D‖ ≤ 2*‖D‖ := by
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [ha]
  linarith

/-- Uniform bound on the incident commutator. The Hamiltonian decomposition
    is exactly the official one, without assuming each summand Hermitian. -/
theorem incident {α J : ℝ} (ha : 1 < α) (hj : 0 ≤ J)
    (hh : IsPowerLawHamiltonian α J H) {x : Fin n} (ho : IsUnitObservable x A) :
    ‖H*A-A*H‖ ≤ 2*J + 4*J*tailSum α := by
  obtain ⟨_,S,D,rfl,hS,hD⟩ := hh
  let w : Fin n → ℝ := fun i => 2*J * (siteDistance x i)^(-α)
  have hw (i) : 0 ≤ w i :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
  have sumw : ∑ i, w i ≤ 2*J*tailSum α := by
    unfold w
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_power ha x) (by positivity)
  have site : ‖(∑ i, S i)*A-A*(∑ i, S i)‖ ≤ 2*J := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
    · exact (comm_estimate _ _ ho.2.2).trans (by linarith [(hS x).2])
    · intro i _ hi
      exact sub_eq_zero.mpr (disjoint_comm (hS i).1 ho.1 (by simp [hi])).eq
  let F : Fin n → Fin n → ℝ := fun i j =>
    (if i = x then w j else 0) + (if j = x then w i else 0)
  have f0 (i j) : 0 ≤ F i j := by
    unfold F
    split_ifs <;> first | exact add_nonneg (hw _) (hw _) | simp [hw]
  have pair (i j : Fin n) (h : i < j) : ‖D i j*A - A*D i j‖ ≤ F i j := by
    have pref := (comm_estimate (D i j) A ho.2.2).trans
      (mul_le_mul_of_nonneg_left (hD i j h).2 (by norm_num : (0:ℝ) ≤ 2))
    by_cases hi : i = x
    · subst i
      simpa [F,w,h.ne',mul_assoc] using pref
    by_cases hj' : j = x
    · subst j
      rw [dist_symm] at pref
      simpa [F,w,hi,mul_assoc] using pref
    have comm := disjoint_comm (hD i j h).1 ho.1
        (by simp [Ne.symm hi, Ne.symm hj'])
    rw [comm.eq,sub_self,norm_zero]
    exact f0 _ _
  have total : ∑ i, ∑ j, F i j ≤ 4*J*tailSum α := by
    unfold F
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f:= fun i j => if i = x then w j else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linarith
  rw [add_mul,mul_add,show ∀ a b c d : SpinMatrix n d,
      a+b-(c+d)=(a-c)+(b-d) from fun a b c d => by abel]
  refine (norm_add_le _ _).trans (add_le_add site (le_trans ?_ total))
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => f0 i j)))
  intro j hj'
  exact pair i j (Finset.mem_filter.mp hj').2

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- Time-Lipschitz bound, uniform over the size of the chain. -/
theorem short_time {α J : ℝ} (ha : 1 < α) (hj : 0 ≤ J)
    (hh : IsPowerLawHamiltonian α J H) {x y : Fin n} (hxy : x ≠ y)
    (ho : IsUnitObservable x A) (hp : IsUnitObservable y B)
    (β t : ℝ) :
    thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t)
      ≤ 2*(2*J+4*J*tailSum α)*|t| := by
  apply (thermal_le β hh.1 _).trans
  have h := (different_sites hxy ho hp).eq
  have he := comm_estimate (heisenberg H A t - A) B hp.2.2
  rw [sub_mul, mul_sub, h, show ∀ u v w : SpinMatrix n d,
    u-w-(v-w)=u-v from fun _ _ _ => by abel] at he
  refine he.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_evolve_sub hh.1 A t).trans
      (mul_le_mul_of_nonneg_right (incident ha hj hh ho) (abs_nonneg t))) (by norm_num)

/-- The J=0 branch of the registered conjecture, for all chain lengths
    and all exponents greater than one. -/
theorem zero_coupling (d : ℕ) (α β ε : ℝ) (ha : 1 < α) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α 0 H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro n H hh x y hxy A B ha' hb t _
  exact (short_time ha le_rfl hh hxy ha' hb β t).trans (by simpa using he.le)

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

abbrev Config (n d : ℕ) := Fin n → Fin d
abbrev HS (n d : ℕ) := EuclideanSpace ℂ (Config n d × Config n d)
abbrev Act (n d : ℕ) := HS n d →L[ℂ] HS n d

/-- Columns first, so the square norm unfolds in precisely trace order. -/
def vec (O : SpinMatrix n d) : HS n d := WithLp.toLp 2 (fun p => O p.2 p.1)
def mat (v : HS n d) : SpinMatrix n d := Matrix.of fun i j => v (j,i)
@[simp] theorem mv (O : SpinMatrix n d) : mat (vec O) = O := rfl
@[simp] theorem vm (v : HS n d) : vec (mat v) = v := rfl

theorem vec_norm (O : SpinMatrix n d) :
    ‖vec O‖ ^ 2 = (trace (Oᴴ * O)).re := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [conjTranspose_apply]
  change ‖O j i‖^2 = ((starRingEnd ℂ) (O j i) * O j i).re
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem vec_sub (X Y : SpinMatrix n d) :
    vec (X-Y) = vec X - vec Y := rfl

def omega (β : ℝ) (H : SpinMatrix n d) := gibbsQuarter β H * gibbsQuarter β H

theorem hv_left (β : ℝ) (hh : H.IsHermitian) (O : SpinMatrix n d) :
    ‖vec (O * omega β H)‖ ≤ ‖O‖ := by
  have hl := tr_left O (omega β H)
  have hn := (quarter_normalized β hh).2
  have he : ‖vec (O * omega β H)‖^2 ≤ ‖O‖^2 := by
    rw [vec_norm]
    exact hl.trans (mul_le_of_le_one_right (sq_nonneg _) hn)
  nlinarith [norm_nonneg O]

/-- The right-weighted and left-weighted squares coincide on skew-adjoint
    inputs. No frequency cutoff is used for this change of norm. -/
theorem skew_thermal (β : ℝ) (hh : H.IsHermitian) {O : SpinMatrix n d}
    (ho : Oᴴ = -O) : thermalFrobenius β H O ≤ ‖vec (O * omega β H)‖ := by
  let W := gibbsQuarter β H
  have hw : Wᴴ = W := (quarter_normalized β hh).1
  let X := O * (W*W)
  let Y := (W*W) * O
  have h := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (X-Y)).trace_nonneg).1
  rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re] at h
  have hxy : trace (Xᴴ * Y) = trace ((W*O*W)ᴴ*(W*O*W)) := by
    dsimp [X,Y]
    simp only [conjTranspose_mul, hw, mul_assoc]
    rw [trace_mul_comm W (W * (Oᴴ * (W * (W * O))))]
    simp only [mul_assoc]
  have hyx : (trace (Yᴴ * X)).re = (trace (Xᴴ * Y)).re := by
    have h' := trace_conjTranspose (Xᴴ * Y)
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at h'
    rw [h']
    simp
  have yy : trace (Yᴴ*Y) = trace (Xᴴ*X) := by
    have hx : Xᴴ = -Y := by unfold X Y; rw [conjTranspose_mul,conjTranspose_mul,hw,ho,mul_neg]
    have hy : Yᴴ = -X := by unfold Y X; rw [conjTranspose_mul,conjTranspose_mul,hw,ho,neg_mul]
    rw [hx,hy,neg_mul,neg_mul,trace_neg,trace_neg,trace_mul_comm X Y]
  rw [hyx,hxy,yy] at h
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩
  rw [vec_norm]
  change (trace ((W*O*W)ᴴ*(W*O*W))).re ≤ (trace (Xᴴ*X)).re
  linarith

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

def rot (H : SpinMatrix n d) (t : ℝ) := exp (t • (Complex.I • H))

theorem rot_star (hh : H.IsHermitian) (t : ℝ) :
    (rot H t)ᴴ = exp (t • (-(Complex.I • H))) := by
  unfold rot
  rw [← star_eq_conjTranspose, star_exp, star_smul, star_trivial, skewH hh]

theorem rot_unitary (hh : H.IsHermitian) (t : ℝ) :
    (rot H t)ᴴ * rot H t = 1 ∧ rot H t * (rot H t)ᴴ = 1 := by
  exact Unitary.mem_iff.mp (rotation_unitary (skewH hh) t)

theorem rot_rotate (hh : H.IsHermitian) (A : SpinMatrix n d) (t : ℝ) :
    heisenberg H A t = rot H t * A * (rot H t)ᴴ := by
  rw [evolve_form,rot_star hh]
  rfl

theorem rot_pass (β : ℝ) (hh : H.IsHermitian) (t : ℝ) :
    Commute (omega β H) (rot H t)ᴴ := by
  rw [rot_star hh]
  have sk : Commute (gibbsQuarter β H) (exp (t • (-(Complex.I • H)))) := by
    unfold gibbsQuarter
    exact (((((Commute.refl H).smul_left _).smul_right Complex.I).neg_right.smul_right t).exp).smul_left _
  exact sk.mul_left sk

theorem spin_norm (hh : H.IsHermitian) (t : ℝ) (A : SpinMatrix n d) :
    ‖heisenberg H A t‖ = ‖A‖ := by
  have sk' : star (-(Complex.I • H)) = - -(Complex.I • H) := by rw [star_neg,skewH hh]
  rw [evolve_form, CStarRing.norm_mul_mem_unitary _ (rotation_unitary sk' t),
    CStarRing.norm_mem_unitary_mul _ (rotation_unitary (skewH hh) t)]

def action (H : SpinMatrix n d) (t : ℝ) : Act n d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => vec (rot H t * mat v * (rot H t)ᴴ)
      map_add' := by
        intro v w
        change vec (rot H t * (mat v + mat w) * (rot H t)ᴴ) = _
        rw [mul_add,add_mul]
        rfl
      map_smul' := by
        intro c v
        change vec (rot H t * (c • mat v) * (rot H t)ᴴ) = _
        rw [mul_smul_comm,smul_mul_assoc]
        rfl }

theorem action_vec (H A : SpinMatrix n d) (t : ℝ) :
    action H t (vec A) = vec (rot H t * A * (rot H t)ᴴ) := rfl

theorem action_insert (β : ℝ) (hh : H.IsHermitian) (A : SpinMatrix n d) (t : ℝ) :
    action H t (vec (A * omega β H)) = vec (heisenberg H A t * omega β H) := by
  rw [action_vec,rot_rotate hh]
  simp only [mul_assoc, (rot_pass β hh t).eq]

theorem action_norm (hh : H.IsHermitian) (t : ℝ) :
    ‖action H t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  let R := rot H t
  have hu : Rᴴ * R = 1 := (rot_unitary hh t).1
  have hi : ∀ A : SpinMatrix n d, ‖action H t (vec A)‖^2 = ‖vec A‖^2 := by
    intro A
    rw [action_vec,vec_norm,vec_norm]
    change (trace ((R*A*Rᴴ)ᴴ*(R*A*Rᴴ))).re = _
    have hid : (R*A*Rᴴ)ᴴ*(R*A*Rᴴ) = R*(Aᴴ*A)*Rᴴ := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul]
      calc
        _ = R*(Aᴴ*(Rᴴ*R)*A)*Rᴴ := by simp only [mul_assoc]
        _ = _ := by rw [hu,mul_one]
    rw [hid,trace_mul_cycle R,hu,one_mul]
  have h := hi (mat v)
  rw [vm] at h
  nlinarith [norm_nonneg v]

theorem action_zero (H : SpinMatrix n d) : action H 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change vec (rot H 0 * mat v * (rot H 0)ᴴ) = v
  simp [rot, NormedSpace.exp_zero]

theorem action_half (H : SpinMatrix n d) (t : ℝ) :
    action H t = action H (t/2)*action H (t/2) := by
  have he : rot H t = rot H (t/2)*rot H (t/2) := by
    unfold rot
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,add_halves]
  apply ContinuousLinearMap.ext
  intro v
  rw [← vm v,mul_apply_eq_comp,action_vec,action_vec,action_vec,he,conjTranspose_mul]
  simp only [mul_assoc]

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

abbrev Slice (n d : ℕ) := Submodule ℂ (HS n d)
def project (W : Slice n d) : Act n d := W.starProjection

theorem pn (W : Slice n d) : ‖project W‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact W.norm_starProjection_apply_le v

theorem qn (W : Slice n d) : ‖1-project W‖ ≤ 1 := by
  change ‖ContinuousLinearMap.id ℂ (HS n d)-W.starProjection‖ ≤ 1
  rw [← Submodule.starProjection_orthogonal]
  exact pn _

theorem skew_readout (hh : H.IsHermitian) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (t : ℝ) : (heisenberg H A t * B - B*heisenberg H A t)ᴴ =
      -(heisenberg H A t * B - B*heisenberg H A t) := by
  rw [rot_rotate hh]
  simp only [conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
    ha.eq,hb.eq,mul_assoc,neg_sub]

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- The observable filter is encoded by its left and right matrices.
It is enough to annihilate the output slice up to an operator-norm error. -/
def detect (F G : SpinMatrix n d) : Act n d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => vec (mat v * G - F * mat v)
      map_add' := by
        intro v w
        change vec ((mat v+mat w)*G-F*(mat v+mat w)) = _
        rw [add_mul, mul_add, add_sub_add_comm]
        rfl
      map_smul' := by
        intro c v
        change vec ((c • mat v)*G-F*(c • mat v)) = _
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
        rfl }

theorem detect_norm (F G : SpinMatrix n d) :
    ‖detect F G‖ ≤ ‖G‖ + ‖F‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have left : ‖vec (F * mat v)‖ ≤ ‖F‖ * ‖v‖ := by
    have hb := tr_left F (mat v)
    rw [← vec_norm, ← vec_norm, vm, ← mul_pow] at hb
    nlinarith [show 0 ≤ ‖F‖*‖v‖ by positivity]
  have right : ‖vec (mat v * G)‖ ≤ ‖G‖ * ‖v‖ := by
    have hb := tr_right G (mat v)
    rw [← vec_norm, ← vec_norm, vm, ← mul_pow] at hb
    nlinarith [show 0 ≤ ‖G‖*‖v‖ by positivity]
  change ‖vec (mat v * G - F * mat v)‖ ≤ _
  rw [vec_sub, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add right left)

theorem readout (β : ℝ) (hh : H.IsHermitian) (ha : A.IsHermitian)
    (hb : B.IsHermitian) (hu : ‖A‖ = 1) (t : ℝ) (F G : SpinMatrix n d)
    (intertwine : F * omega β H = omega β H * G) :
    thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t)
    ≤ ‖detect F G (action H t (vec (A * omega β H)))‖ + 2 * ‖B-F‖ := by
  apply (skew_thermal β hh (skew_readout hh ha hb t)).trans
  rw [action_insert β hh]
  let M := heisenberg H A t
  let Q := omega β H
  have he : detect F G (vec (M*Q)) = vec ((M*F-F*M)*Q) := by
    change vec (M*Q*G - F*(M*Q)) = _
    rw [mul_assoc, ← show F*Q = Q*G from intertwine, sub_mul]
    simp only [mul_assoc]
  change ‖vec ((M*B-B*M)*Q)‖ ≤ ‖detect F G (vec (M*Q))‖ + _
  rw [he]
  have triangle := norm_sub_le (vec ((M*F-F*M)*Q)) (vec (((B-F)*M-M*(B-F))*Q))
  rw [← vec_sub, ← sub_mul, show M*F-F*M-((B-F)*M-M*(B-F))=M*B-B*M by noncomm_ring] at triangle
  refine triangle.trans (add_le_add le_rfl ?_)
  exact (hv_left β hh _).trans (comm_estimate _ M ((spin_norm hh _ _).trans hu))

/-- Transfer an actual vector and test it at the output. -/
theorem detect_bound {K δ η : ℝ} (hK : 0 ≤ K)
    (D U P Q : Act n d) (z : HS n d)
    (hd : ‖D‖ ≤ K) (hu : ‖U‖ ≤ 1) (hq : ‖1-Q‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (input : ‖(1-P) z‖ ≤ η) (output : ‖D*Q‖ ≤ η)
    (transport : ‖(1-Q)*U*P‖ ≤ δ) :
    ‖D (U z)‖ ≤ η + K*(δ+η) := by
  have hz' : ‖U z‖ ≤ 1 :=
    (U.le_opNorm z).trans ((mul_le_of_le_one_right (norm_nonneg _) hz).trans hu)
  have h1 : ‖(D*Q) (U z)‖ ≤ η :=
    ((D*Q).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hz').trans output)
  have h2 : ‖((1-Q)*U*P) z‖ ≤ δ :=
    (((1-Q)*U*P).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hz).trans transport)
  have h3 : ‖((1-Q)*U) ((1-P) z)‖ ≤ η := by
    have ht : ‖(1-Q)*U‖ ≤ 1 :=
      (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hq)
    exact (((1-Q)*U).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ht).trans input)
  have hzq : ‖(1-Q) (U z)‖ ≤ δ + η := by
    have hi : (1-Q) (U z) = ((1-Q)*U*P) z + ((1-Q)*U) ((1-P) z) := by
      simp only [mul_apply_eq_comp,_root_.sub_apply,one_apply_eq_self,map_sub]
      abel
    rw [hi]
    exact (norm_add_le _ _).trans (add_le_add h2 h3)
  have id : D (U z) = (D*Q) (U z) + D ((1-Q) (U z)) := by
    simp only [mul_apply_eq_comp,_root_.sub_apply,one_apply_eq_self,map_sub]
    abel
  rw [id]
  exact (norm_add_le _ _).trans (add_le_add h1
    ((D.le_opNorm _).trans (mul_le_mul hd hzq (norm_nonneg _) hK)))

end SpinCut
end
