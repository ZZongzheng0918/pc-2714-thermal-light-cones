open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

variable {α J : ℝ} (P : Bonds α J H) (hj : 0 ≤ J) (R : Finset (Fin n))

def affineCut (u : ℝ) :=
  (deleteEdges P hj R).D + u • (H - (deleteEdges P hj R).D)

theorem support_scale {T : Finset (Fin n)} (h : SupportedOn T A) (u : ℝ) :
    SupportedOn T (u • A) := by
  obtain ⟨M,rfl⟩ := h
  refine ⟨u • M,?_⟩
  ext i j : 1
  simp only [Matrix.smul_apply,extendByIdentity,of_apply]
  split_ifs <;> simp

theorem affine_power (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    IsPowerLawHamiltonian α J (affineCut P hj R u) := by
  let E := deleteEdges P hj R
  have hr := E.power.1
  have hh := total_herm P
  let q := fun i j => if i ∈ R ↔ j ∈ R then P.q i j else u • P.q i j
  refine ⟨hr.add ((hh.sub hr).smul (show IsSelfAdjoint u from star_trivial _)),P.p,q,?_,
    fun i => ⟨(P.site i).1,(P.site i).2.1⟩,?_⟩
  · rw [affineCut,edge_difference]
    change (restrictBlock P R + restrictBlock P Rᶜ) + _ = _
    rw [block_sum,add_assoc,Finset.smul_sum,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.smul_sum,Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases a : i ∈ R <;> by_cases b : j ∈ R <;> simp [q,kept,a,b]
  · intro i j hij
    obtain ⟨supp,bnd,_⟩ := P.pair i j hij
    unfold q
    split
    · exact ⟨supp,bnd⟩
    · refine ⟨support_scale supp _,?_⟩
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans bnd

def generator (f : ℝ → ℂ) (u : ℝ) :=
  average f (affineCut P hj R u) (H - (deleteEdges P hj R).D)

def generatorBound (α J : ℝ) (f : ℝ → ℂ) :=
  (∫ t, ‖f t‖) * (J*edgeSeries α)

theorem generator_bound (ha : 2 < α) (st : ∃ b, Straight R b)
    (f : ℝ → ℂ) (hf : Integrable f) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ‖generator P hj R f u‖ ≤ generatorBound α J f := by
  obtain ⟨b,s⟩ := st
  unfold generator average generatorBound
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hf.norm.mul_const _)
  refine Filter.Eventually.of_forall fun t => ?_
  rw [norm_smul,spin_norm (affine_power P hj R u hu).1]
  exact mul_le_mul_of_nonneg_left (edge_norm P ha hj s) (norm_nonneg _)

theorem spin_one_le (n d : ℕ) : ‖(1 : SpinMatrix n d)‖ ≤ 1 := by
  cases isEmpty_or_nonempty (Config n d) with
  | inl empty =>
    have eq : (1 : SpinMatrix n d) = 0 := by ext i; exact isEmptyElim i
    rw [eq,norm_zero]
    exact zero_le_one
  | inr ne =>
    let _ : Nonempty (Fin n → Fin d) := ne
    exact norm_one.le

theorem linear_growth {V W : ℝ → SpinMatrix n d} {c : ℝ}
    (hc : 0 ≤ c) (init : V 0 = 1) (diff : ∀ u ∈ Set.Icc (0:ℝ) 1, HasDerivAt V (W u) u)
    (rate : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖W u‖ ≤ c * ‖V u‖)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ‖V u‖ ≤ Real.exp (c+1) := by
  have base : ‖V 0‖ ≤ Real.exp ((c+1)*0) := by
    rw [init,mul_zero,Real.exp_zero]
    exact spin_one_le n d
  have gd (x : ℝ) : HasDerivAt (fun u => Real.exp ((c+1)*u))
      ((c+1)*Real.exp ((c+1)*x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (c+1)).exp
  have less (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1)
      (hit : ‖V x‖ = Real.exp ((c+1)*x)) :
      ‖W x‖ < (c+1)*Real.exp ((c+1)*x) := by
    have h := rate x (Set.Ico_subset_Icc_self hx)
    rw [hit] at h
    linarith [Real.exp_pos ((c+1)*x)]
  have e : ‖V u‖ ≤ Real.exp ((c+1)*u) :=
    image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      (fun x hx => (diff x hx).continuousAt.continuousWithinAt)
      (fun x hx => (diff x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
      base gd less hu
  exact e.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hu.2))

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
theorem omega_full (β : ℝ) (hh : H.IsHermitian) (hne : omega β H ≠ 0) :
    ‖vec (omega β H)‖ = 1 := by
  let Q := exp ((-(β:ℂ)/4) • H)
  let z := (trace (exp ((-(β:ℂ)) • H))).re
  let k := z ^ (-(1/4) : ℝ)
  have hq : Qᴴ = Q := quarter_star β hh
  have hn : (trace (Q*Q*(Q*Q))).re = z := by rw [show Q*Q*(Q*Q) = _ from quarter_exp β H]
  have hz : 0 ≤ z := by
    have h := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (Q*Q)).trace_nonneg).1
    rw [conjTranspose_mul,hq,hn] at h
    exact h
  have hk : k^4*z = 1 := by
    unfold k
    rw [← Real.rpow_mul_natCast hz, show -(1/4:ℝ)*(↑(4:ℕ):ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
    rcases hz.eq_or_lt with h|h
    · exfalso
      apply hne
      change ((k:ℂ) • Q)*((k:ℂ) • Q) = 0
      have hk0 : k = 0 := by
        unfold k
        rw [← h,Real.zero_rpow (by norm_num : -(1/4:ℝ) ≠ 0)]
      simp [hk0]
    · exact inv_mul_cancel₀ h.ne'
  let W := (k:ℂ) • Q
  have hW : Wᴴ = W := by unfold W; rw [conjTranspose_smul, hq]; simp
  suffices he : ‖vec (omega β H)‖^2 = 1 by nlinarith [norm_nonneg (vec (omega β H))]
  rw [vec_norm]
  change (trace ((W*W)ᴴ*(W*W))).re = 1
  rw [conjTranspose_mul,hW]
  have hid : W*W*(W*W) = ((k^4:ℝ):ℂ) • (Q*Q*(Q*Q)) := by
    unfold W
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_pow]
    congr 1
    ring
  rw [hid, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hn]
  exact hk

theorem vec_scale (z : ℂ) (M : SpinMatrix n d) :
    ‖vec (z • M)‖ = ‖z‖ * ‖vec M‖ := by
  rw [← norm_smul]
  rfl

theorem ratio_bound {c : ℝ} {β : ℝ} {D S : SpinMatrix n d}
    (hh : H.IsHermitian) (hd : D.IsHermitian) (hne : omega β H ≠ 0)
    (hc : ‖S‖ ≤ c) (z : ℂ) (he : z • omega β H = S * omega β D * Sᴴ) :
    ‖z‖ ≤ c*c := by
  have h1 := tr_left S (omega β D)
  have h2 := tr_right Sᴴ (S*omega β D)
  rw [← vec_norm,← vec_norm,← mul_pow] at h1
  rw [← vec_norm,← vec_norm,← he,vec_scale,omega_full _ hh hne,
    ← star_eq_conjTranspose S,norm_star,mul_one,← mul_pow] at h2
  have q1 : ‖vec (S*omega β D)‖ ≤ ‖S‖ * ‖vec (omega β D)‖ := by
    nlinarith [show 0 ≤ ‖S‖*‖vec (omega β D)‖ by positivity]
  have q2 : ‖z‖ ≤ ‖S‖*‖vec (S*omega β D)‖ := by
    nlinarith [show 0 ≤ ‖S‖*‖vec (S*omega β D)‖ by positivity]
  exact q2.trans (mul_le_mul hc (q1.trans ((mul_le_of_le_one_right
    (norm_nonneg _) (omega_norm β hd)).trans hc)) (norm_nonneg _) ((norm_nonneg _).trans hc))

theorem scaled_chart {c β : ℝ} {D S T : SpinMatrix n d}
    (hh : H.IsHermitian) (hd : D.IsHermitian) (hc : 1 ≤ c)
    (hs : ‖S‖ ≤ c) (ht : ‖T‖ ≤ c) (ts : T*S=1)
    (z : ℂ) (hz : z ≠ 0) (he : omega β H = z • (S * omega β D * Sᴴ)) :
    ∃ C : GibbsChart β H D (c*c*c), C.S = S ∧ C.T = T := by
  have cp : 0 ≤ c := by linarith
  have cc := le_mul_of_one_le_left cp hc
  have cub : c ≤ c*c*c := le_mul_of_one_le_left cp (hc.trans cc)
  have st := mul_eq_one_comm.mp ts
  by_cases he0 : omega β D = 0
  · have q := (spin_one_le n d).trans (hc.trans cub)
    refine ⟨⟨S,T,1,1,st,ts,one_mul _,hs.trans cub,ht.trans cub,q,q,?_⟩,rfl,rfl⟩
    rw [he,he0]
    simp
  have back : z • omega β D = T * omega β H * Tᴴ := by
    rw [he,mul_smul_comm,smul_mul_assoc,← mul_assoc,← mul_assoc,ts,one_mul,
      mul_assoc,← conjTranspose_mul,ts,conjTranspose_one,mul_one]
  have h0 : omega β H ≠ 0 := by
    intro e
    rw [e,mul_zero,zero_mul] at back
    exact (smul_ne_zero hz he0) back
  have b1 := ratio_bound hd hh he0 ht z back
  have inv : z⁻¹ • omega β H = S * omega β D * Sᴴ := by rw [he,inv_smul_smul₀ hz]
  have b2 := ratio_bound hh hd h0 hs z⁻¹ inv
  refine ⟨⟨S,T,z • Sᴴ,z⁻¹ • Tᴴ,st,ts,?_,hs.trans cub,ht.trans cub,?_,?_,?_⟩,rfl,rfl⟩
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ hz,one_smul,
      ← conjTranspose_mul,ts,conjTranspose_one]
  · rw [norm_smul,← star_eq_conjTranspose,norm_star]
    exact mul_le_mul b1 hs (norm_nonneg _) (by positivity)
  · rw [norm_smul,← star_eq_conjTranspose,norm_star]
    exact mul_le_mul b2 ht (norm_nonneg _) (by positivity)
  · rw [mul_smul_comm,he]

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- No norm, inverse, normalization bound, or commutator estimate is
    imposed on the two solutions of the transport equations. -/
structure AffineFlow {α J : ℝ} (hj : 0 ≤ J) (f : ℝ → ℂ) (β : ℝ)
    (P : Bonds α J H) (R : Finset (Fin n)) where
  S : ℝ → SpinMatrix n d
  T : ℝ → SpinMatrix n d
  init : S 0 = 1
  init_inv : T 0 = 1
  forward : ∀ u ∈ Set.Icc (0:ℝ) 1, HasDerivAt S (generator P hj R f u * S u) u
  backward : ∀ u ∈ Set.Icc (0:ℝ) 1, HasDerivAt T (-(T u * generator P hj R f u)) u
  gibbs : ∃ z : ℂ, z ≠ 0 ∧ omega β H = z • (S 1 * omega β (deleteEdges P hj R).D * (S 1)ᴴ)

def growth (α J : ℝ) (f : ℝ → ℂ) := Real.exp (generatorBound α J f + 1)

def allowance (α J : ℝ) (f : ℝ → ℂ) := growth α J f * growth α J f * growth α J f

variable {α β J : ℝ} {hj : 0 ≤ J} {f : ℝ → ℂ} {P : Bonds α J H}
  {R : Finset (Fin n)}

theorem generator_nonneg (α : ℝ) (hj : 0 ≤ J) (f : ℝ → ℂ) :
    0 ≤ generatorBound α J f :=
  mul_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (mul_nonneg hj (series_nonneg α))

theorem growth_bounds (α : ℝ) (hj : 0 ≤ J) (f : ℝ → ℂ) :
    1 ≤ growth α J f ∧ growth α J f ≤ allowance α J f := by
  have hp : 1 ≤ growth α J f :=
    Real.one_le_exp_iff.mpr (add_nonneg (generator_nonneg α hj f) zero_le_one)
  exact ⟨hp, le_mul_of_one_le_left (zero_le_one.trans hp)
    (one_le_mul_of_one_le_of_one_le hp hp)⟩

theorem flow_inverse (V : AffineFlow hj f β P R) : V.T 1 * V.S 1 = 1 := by
  have der (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun v => V.T v * V.S v) (0 : SpinMatrix n d) (Set.Icc 0 1) u := by
    have he := ((V.backward u hu).mul (V.forward u hu)).hasDerivWithinAt (s:=Set.Icc 0 1)
    rw [neg_mul,mul_assoc,neg_add_cancel] at he
    exact he
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le der
    (fun _ _ => norm_zero.le) (convex_Icc _ _) (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  simpa [V.init,V.init_inv,sub_eq_zero] using he

theorem flow_growth (ha : 2 < α) (hf : Integrable f) (st : ∃ b, Straight R b)
    (V : AffineFlow hj f β P R) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ‖V.S u‖ ≤ growth α J f ∧ ‖V.T u‖ ≤ growth α J f := by
  have hp := generator_nonneg α hj f
  constructor
  · apply linear_growth hp V.init V.forward _ u hu
    intro v hv
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (generator_bound P hj R ha st f hf v hv) (norm_nonneg _))
  · apply linear_growth hp V.init_inv V.backward _ u hu
    intro v hv
    rw [norm_neg,mul_comm (generatorBound _ _ _)]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (generator_bound P hj R ha st f hf v hv) (norm_nonneg _))

theorem bounded_chart (ha : 2 < α) (hf : Integrable f) (st : ∃ b, Straight R b)
    (V : AffineFlow hj f β P R) :
    ∃ C : GibbsChart β H (deleteEdges P hj R).D (allowance α J f),
      C.S = V.S 1 ∧ C.T = V.T 1 ∧ Nonempty (CutPath hj f P R C) := by
  obtain ⟨z,hz,link⟩ := V.gibbs
  have hb := flow_growth ha hf st V 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hg := growth_bounds α hj f
  obtain ⟨C,hs,ht⟩ := scaled_chart (total_herm P) (deleteEdges P hj R).power.1
    hg.1 hb.1 hb.2 (flow_inverse V) z hz link
  refine ⟨C,hs,ht,⟨⟨V.S,V.T,affineCut P hj R,affine_power P hj R,
    V.init,V.init_inv,hs.symm,ht.symm,?_,?_,?_⟩⟩⟩
  · intro u hu
    have h := flow_growth ha hf st V u hu
    exact ⟨h.1.trans hg.2,h.2.trans hg.2⟩
  · exact fun u hu => (V.forward u hu).hasDerivWithinAt
  · exact fun u hu => (V.backward u hu).hasDerivWithinAt

end SpinCut
end
