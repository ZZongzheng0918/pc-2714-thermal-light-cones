open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
theorem velocity_covariant (hh : H.IsHermitian) (z : HS n d) (t : ℝ) :
    velocity H (action H t z) = action H t (velocity H z) := by
  have h₁ := orbit_deriv hh z 0
  rw [action_zero, one_apply_eq_self] at h₁
  have h₂ := ((action H t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h₁
  have h₃ := (orbit_deriv hh z (t+0)).scomp 0 ((hasDerivAt_id' (0:ℝ)).const_add t)
  rw [add_zero t, one_smul] at h₃
  have eq : ((fun u => action H u z) ∘ fun u => t+u) =
      (fun v => ((action H t).restrictScalars ℝ) v) ∘ (fun u => action H u z) := by
    funext u
    simp only [Function.comp_apply, action_plus, mul_apply_eq_comp]
    rfl
  rw [eq] at h₃
  exact h₃.unique h₂

theorem velocity_bound {α J : ℝ} (ha : 1 < α) (hj : 0 ≤ J)
    (hh : IsPowerLawHamiltonian α J H) {x : Fin n} (ho : IsUnitObservable x A)
    (β t : ℝ) : ‖velocity H (action H t (vec (A*omega β H)))‖ ≤
      2*J + 4*J*tailSum α := by
  rw [velocity_covariant hh.1]
  apply ((action H t).le_of_opNorm_le (action_norm hh.1 t) _).trans
  rw [one_mul]
  have h : Commute (omega β H) H := by
    obtain ⟨c,hc⟩ := heat_form H β
    rw [hc]
    exact (((Commute.refl H).smul_left _).exp_left).smul_left _
  have e : velocity H (vec (A*omega β H)) =
      vec ((Complex.I • (H*A-A*H))*omega β H) := by
    unfold velocity
    rw [mv, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
    simp only [sub_mul, mul_assoc, h.eq]
  rw [e]
  apply (hv_left β hh.1 _).trans
  rw [norm_smul, Complex.norm_I, one_mul]
  exact incident ha hj hh ho

theorem orbit_isometry (hh : H.IsHermitian) (v : HS n d) (t : ℝ) :
    ‖action H t v‖ = ‖v‖ := by
  have h (u : ℝ) (w : HS n d) : ‖action H u w‖ ≤ ‖w‖ :=
    ((action H u).le_of_opNorm_le (action_norm hh u) w).trans (by simp)
  refine le_antisymm (h _ _) ?_
  have k := h (-t) (action H t v)
  rw [← mul_apply_eq_comp, ← action_plus, neg_add_cancel, action_zero, one_apply_eq_self] at k
  exact k

theorem complementary_rate (hh : H.IsHermitian) (W : Slice n d) (v : HS n d) :
    (2 * inner ℝ (project W v) (project W (velocity H v))) +
    (2 * inner ℝ ((1-project W) v) ((1-project W) (velocity H v))) = 0 := by
  have r := orbit_deriv hh v 0
  rw [action_zero, one_apply_eq_self] at r
  have a := (((project W).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 r).norm_sq
  have b := ((((1 : Act n d)-project W).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 r).norm_sq
  have f := a.add b
  simp only [Function.comp_apply, action_zero, one_apply_eq_self] at f
  apply f.unique
  apply (hasDerivAt_const (0:ℝ) (‖v‖^2)).congr_of_eventuallyEq
  filter_upwards with t
  exact (split_energy W (action H t v)).trans (by rw [orbit_isometry hh])

theorem flux_envelope (hh : H.IsHermitian) (V : ℕ → Slice n d)
    (z : HS n d) (i : ℕ) :
    flux H V z i ≤ 2 * min ‖project (V i) z‖ ‖(1-project (V i)) z‖ * ‖velocity H z‖ := by
  have est (R : Act n d) (hr : ‖R‖ ≤ 1) :
      |2 * inner ℝ (R z) (R (velocity H z))| ≤ 2 * ‖R z‖ * ‖velocity H z‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (abs_real_inner_le_norm _ _).trans
    exact mul_le_mul_of_nonneg_left ((R.le_of_opNorm_le hr _).trans (by simp)) (norm_nonneg _)
  rcases le_total ‖project (V i) z‖ ‖(1-project (V i)) z‖ with h|h
  · rw [min_eq_left h]
    have e := eq_neg_of_add_eq_zero_right (complementary_rate hh (V i) z)
    unfold flux
    dsimp only
    rw [e, abs_neg]
    exact est _ (pn _)
  · rw [min_eq_right h]
    exact est _ (qn _)

theorem physical_flux_bound {α J : ℝ} (ha : 1 < α) (hj : 0 ≤ J)
    (hh : IsPowerLawHamiltonian α J H) {x : Fin n} (ho : IsUnitObservable x A)
    (β t : ℝ) (V : ℕ → Slice n d) (i : ℕ) :
    let z := action H t (vec (A*omega β H))
    flux H V z i ≤ 2 * min ‖project (V i) z‖ ‖(1-project (V i)) z‖ *
      (2*J + 4*J*tailSum α) := by
  intro z
  exact (flux_envelope hh.1 V z i).trans
    (mul_le_mul_of_nonneg_left (velocity_bound ha hj hh ho β t) (by positivity))

end SpinCut
end
