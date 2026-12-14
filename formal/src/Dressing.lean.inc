open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {S T W V : Slice n d} {K : ℝ}

/-- A change of variables between a bare slice S and its dressed slice W.
    It suffices to control the backward map on the full Hilbert space. -/
structure Dressing (S W : Slice n d) (K : ℝ) where
  fwd : Act n d
  back : Act n d
  cancel : fwd * back = 1
  forward : ∀ z ∈ S, fwd z ∈ W
  backward : ∀ z ∈ W, back z ∈ S
  forward_bound : ‖fwd‖ ≤ K
  backward_bound : ‖back‖ ≤ K

theorem project_mem (W : Slice n d) (z : HS n d) : project W z ∈ W := by
  exact W.starProjection_apply_mem z

theorem no_loss {v : HS n d} (hv : v ∈ W) : (1-project W) v = 0 := by
  rw [_root_.sub_apply,one_apply_eq_self,sub_eq_zero]
  exact (Submodule.starProjection_eq_self_iff.mpr hv).symm

theorem pull (E : Dressing S W K) :
    project S * (E.back * project W) = E.back * project W := by
  apply ContinuousLinearMap.ext
  intro z
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  exact Submodule.starProjection_eq_self_iff.mpr (E.backward _ (project_mem _ z))

theorem pull_bound (E : Dressing S W K) : ‖E.back * project W‖ ≤ K :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (pn _)).trans E.backward_bound)

/-- The actual vector, including any Gibbs normalization, can be pulled
    back first. Only a commutator with the dressing remains to be bounded. -/
theorem input_error (E : Dressing S W K) (L : Act n d)
    (z : HS n d) (hz : z ∈ W) (hz' : ‖z‖ ≤ 1)
    (pres : ∀ v ∈ S, L v ∈ S) :
    ‖(1-project W) (L z)‖ ≤ ‖L*E.fwd-E.fwd*L‖ * K := by
  have hn : ‖E.back z‖ ≤ K := (E.back.le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hz').trans E.backward_bound)
  have vanish := no_loss (E.forward _ (pres _ (E.backward _ hz)))
  have recov : E.fwd (E.back z) = z := by
    rw [← mul_apply_eq_comp,E.cancel,one_apply_eq_self]
  have he : (1-project W) ((L*E.fwd-E.fwd*L) (E.back z)) = (1-project W) (L z) := by
    have hi : (L*E.fwd-E.fwd*L) (E.back z) = L z - E.fwd (L (E.back z)) := by
      rw [_root_.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,recov]
    rw [hi,map_sub,vanish,sub_zero]
  rw [← he]
  refine ((1-project W).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (qn _)).trans ?_)
  exact ((L*E.fwd-E.fwd*L).le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

theorem output_error (E : Dressing T V K) (D D₀ : Act n d)
    (kill : ∀ v ∈ T, D₀ v = 0) :
    ‖D * project V‖ ≤ ‖D-D₀‖ + ‖D₀*E.fwd-E.fwd*D₀‖ * K := by
  have vanish : D₀ * (E.back * project V) = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    exact kill _ (E.backward _ (project_mem _ z))
  have ident : D * project V = (D-D₀)*project V +
      (D₀*E.fwd-E.fwd*D₀)*(E.back*project V) := by
    rw [sub_mul, sub_mul, mul_assoc D₀ E.fwd, mul_assoc E.fwd D₀, vanish, mul_zero,
      ← mul_assoc E.fwd E.back, E.cancel, one_mul, sub_zero,sub_add_cancel]
  rw [ident]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (pn _)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (pull_bound E) (norm_nonneg _))))

/-- The first approximation M may act arbitrarily outside the bare
    input slice. The second approximation L * Z lands in the target
    slice, before the last dressing. -/
theorem step_error (E : Dressing S W K) (F : Dressing T V K)
    (U M L Z : Act n d) (right : ∀ z ∈ S, Z z ∈ T)
    (left : ∀ v ∈ T, L v ∈ T) :
    ‖(1-project V)*U*project W‖ ≤
      K * (‖(F.back*U*E.fwd-M)*project S‖ + ‖(M-L*Z)*project S‖) * K := by
  let R := E.back * project W
  let Q := 1-project V
  have hr : project S * R = R := pull E
  have hv : Q * F.fwd * (L * Z) * R = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [mul_apply_eq_comp]
    exact no_loss (F.forward _ (left _ (right _ (E.backward _ (project_mem _ z)))))
  have hx : Q * F.fwd * (F.back*U*E.fwd) * R = Q*U*project W := by
    unfold R
    simp only [mul_assoc]
    rw [← mul_assoc E.fwd E.back,E.cancel,one_mul,← mul_assoc F.fwd F.back,
      F.cancel,one_mul]
  have idn : Q * F.fwd * ((F.back*U*E.fwd-M)*project S + (M-L*Z)*project S) * R =
      Q*U*project W := by
    rw [← add_mul, sub_add_sub_cancel, mul_assoc (Q*F.fwd) (_*_) R,
      mul_assoc _ (project S) R, hr, ← mul_assoc, mul_sub, sub_mul, hx, hv, sub_zero]
  change ‖Q*U*project W‖ ≤ _
  rw [← idn]
  have hk : 0 ≤ K := (norm_nonneg _).trans E.forward_bound
  have hf : ‖Q*F.fwd‖ ≤ K :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (qn _)).trans F.forward_bound)
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ (pull_bound E) (norm_nonneg _) (by positivity))
  exact (norm_mul_le _ _).trans (mul_le_mul hf (norm_add_le _ _) (norm_nonneg _) hk)

/-- Multiplication by the left probe on the actual Hilbert-Schmidt space. -/
def leftProbe (A : SpinMatrix n d) : Act n d := detect (-A) 0

theorem probe_vec (A O : SpinMatrix n d) :
    leftProbe A (vec O) = vec (A*O) := by
  change vec (O*0-(-A)*O) = _
  rw [mul_zero,neg_mul,sub_neg_eq_add,zero_add]

theorem omega_norm (β : ℝ) {H : SpinMatrix n d} (hh : H.IsHermitian) :
    ‖vec (omega β H)‖ ≤ 1 := by
  have h : ‖vec (omega β H)‖^2 ≤ 1 := by
    rw [vec_norm]
    exact (quarter_normalized β hh).2
  nlinarith

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ}

/-- Concrete local tasks in Sections 5-7. No propagated commutator or
    transfer estimate on dressed projections occurs among the assumptions.
    All bounds use one constant chosen before the volume and the probes. -/
def LocalEstimates (d : ℕ) (α β J : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 1 ≤ K ∧
    ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
    ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
    IsUnitObservable x A → IsUnitObservable y B →
    ∃ (W : ℝ → Slice n d) (F G : SpinMatrix n d),
      (∀ a b t : ℝ, a < b → |t| ≤ 1 →
        ∃ (S T : Slice n d) (E : Dressing S (W a) K) (D : Dressing T (W b) K)
          (M L Z : Act n d),
          (∀ v ∈ S, Z v ∈ T) ∧ (∀ v ∈ T, L v ∈ T) ∧
          ‖(D.back*action H t*E.fwd-M)*project S‖ ≤ K * (1/(b-a))^(α-3/2) ∧
          ‖(M-L*Z)*project S‖ ≤ K * (1/(b-a))^(α-3/2)) ∧
      (∃ (S : Slice n d) (E : Dressing S (W 0) K), vec (omega β H) ∈ W 0 ∧
        (∀ v ∈ S, leftProbe A v ∈ S) ∧
        ‖leftProbe A * E.fwd-E.fwd * leftProbe A‖ ≤ K / siteDistance x y) ∧
      F * omega β H = omega β H * G ∧ ‖B-F‖ ≤ δ ∧ ‖G‖+‖F‖ ≤ K ∧
      (∃ (T : Slice n d) (D : Dressing T (W (siteDistance x y/2)) K) (D₀ : Act n d),
        (∀ v ∈ T, D₀ v = 0) ∧ ‖detect F G - D₀‖ ≤ K / siteDistance x y ∧
        ‖D₀*D.fwd-D.fwd*D₀‖ ≤ K / siteDistance x y)

theorem spatial_of_local (d : ℕ) (α β J : ℝ) (given : LocalEstimates d α β J) :
    SpatialInput d α β J := by
  intro δ hδ
  obtain ⟨K,hK,h⟩ := given δ hδ
  have k0 : 0 ≤ K := by linarith
  have k2 : K ≤ K*K := le_mul_of_one_le_right k0 hK
  have k3 : K*K ≤ K*K*K := le_mul_of_one_le_right (by positivity) hK
  have k4 : K ≤ 2*K^3 := by nlinarith
  refine ⟨2*K^3,hK.trans k4,?_⟩
  intro n H hh x y hxy A B ha hb
  obtain ⟨W,F,G,step,ent,pass,app,gb,ext⟩ := h n H hh x y hxy A B ha hb
  have hr : 0 ≤ siteDistance x y := abs_nonneg _
  refine ⟨W,F,G,?_,?_,pass,app,gb.trans k4,?_⟩
  · intro a b t hab ht
    obtain ⟨S,T,E,D,M,L,Z,hz,hl,err₁,err₂⟩ := step a b t hab ht
    refine (step_error E D _ M L Z hz hl).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add err₁ err₂) k0) k0)
    exact le_of_eq (by ring)
  · obtain ⟨S,E,hz,hpres,hcomm⟩ := ent
    rw [← probe_vec]
    refine (input_error E _ _ hz (omega_norm β hh.1) hpres).trans
      ((mul_le_mul_of_nonneg_right hcomm k0).trans ?_)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hr
  · obtain ⟨T,D,D₀,kill,diff,comm⟩ := ext
    refine (output_error D _ D₀ kill).trans
      ((add_le_add diff (mul_le_mul_of_nonneg_right comm k0)).trans ?_)
    rw [div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hr

theorem upper_of_local (d : ℕ) (α β J ε : ℝ) (hα : 5/2 < α)
    (hj : 0 ≤ J) (he : 0 < ε) (estimates : LocalEstimates d α β J) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  exact upper_of_spatial d α β J ε hα hj he (spatial_of_local d α β J estimates)

end SpinCut
end
