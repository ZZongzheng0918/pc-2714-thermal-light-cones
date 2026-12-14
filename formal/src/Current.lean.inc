open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

def velocity (H : SpinMatrix n d) (z : HS n d) : HS n d :=
  vec ((Complex.I • H)*mat z - mat z*(Complex.I • H))

theorem orbit_deriv (hh : H.IsHermitian) (z : HS n d) (t : ℝ) :
    HasDerivAt (fun u => action H u z) (velocity H (action H t z)) t := by
  let L : SpinMatrix n d →L[ℝ] HS n d :=
    LinearMap.toContinuousLinearMap
      { toFun := vec
        map_add' := by intro X Y; rfl
        map_smul' := by intro r X; rfl }
  have e (u : ℝ) : action H u z = vec (heisenberg H (mat z) u) := by
    rw [rot_rotate hh,← action_vec,vm]
  simp_rw [e]
  exact L.hasFDerivAt.comp_hasDerivAt t (flow_deriv H (mat z) t)

theorem threshold_deriv (δ q : ℝ) :
    HasDerivAt (threshold δ) (deriv (threshold δ) q) q := by
  have d : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n:=1)).differentiable (by simp)
  apply DifferentiableAt.hasDerivAt
  unfold threshold
  fun_prop

theorem quiet_threshold {δ q : ℝ} (hd : 0 < δ) (h : q < δ^2 ∨ 4*δ^2 < q) :
    deriv (threshold δ) q = 0 := by
  rcases h with h|h
  · have e : HasDerivAt (threshold δ) 0 q := by
      apply (hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with x hx
      unfold threshold
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hx)) (by positivity)),mul_zero]
    exact e.deriv
  · have e : HasDerivAt (threshold δ) 0 q := by
      apply (hasDerivAt_const q δ).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with x hx
      change 4*δ^2 < x at hx
      unfold threshold
      rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr
        (by linarith)),mul_one]
    exact e.deriv

def current (H : SpinMatrix n d) (V : ℕ → Slice n d) (m : ℕ) (δ : ℝ) (z : HS n d) :=
  ∑ k ∈ Finset.range m,
    let Q := 1-project (V (m+k))
    deriv (threshold δ) (‖Q z‖^2) * (2 * inner ℝ (Q z) (Q (velocity H z)))

theorem current_identity (hh : H.IsHermitian) (V : ℕ → Slice n d)
    (m : ℕ) (δ : ℝ) (z : HS n d) (t : ℝ) :
    HasDerivAt (fun u => score V m δ (action H u z)) (current H V m δ (action H t z)) t := by
  unfold score current
  apply HasDerivAt.fun_sum
  intro k _
  let Q := (1-project (V (m+k))).restrictScalars ℝ
  have d := Q.hasFDerivAt.comp_hasDerivAt t (orbit_deriv hh z t)
  exact (threshold_deriv δ _).comp t d.norm_sq

/-- Only an instantaneous signed sum on the physical orbit is required.
    The constant may depend on the contact threshold. -/
def CurrentInput (d : ℕ) {α β J : ℝ} (ha : 2 < α) (hb : 0 < β) (hj : 0 ≤ J) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
  ∃ P : Bonds α J H, ∀ x y : Fin n, x ≠ y → ∀ A : SpinMatrix n d, IsUnitObservable x A →
    let V := segments (chartFamily ha hb hj P x y)
    let r := siteDistance x y
    let m := ⌊r/4⌋₊
    ∀ t : ℝ, |t| ≤ r+1 →
      |current H V m δ (action H t (vec (A*omega β H)))| ≤ C

theorem drift_of_current {α β J : ℝ} {ha : 2 < α} {hb : 0 < β} {hj : 0 ≤ J}
    (input : CurrentInput d ha hb hj) : DriftInput d ha hb hj := by
  intro δ dp
  obtain ⟨C,hc,get⟩ := input δ dp
  refine ⟨C,hc,?_⟩
  intro n H hh
  obtain ⟨P,test⟩ := get n H hh
  refine ⟨P,?_⟩
  intro x y hxy A hA V r m F t u ht hu
  let z := vec (A*omega β H)
  have h : |t+u| ≤ r+1 := (abs_add_le t u).trans (add_le_add ht hu)
  have h₀ : |t| ≤ r+1 := by linarith
  have q := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s:=Set.Icc (-(r+1)) (r+1)) (f:=F) (f':=fun v => current H V m δ (action H v z))
    (fun v _ => (current_identity hh.1 V m δ z v).hasDerivWithinAt)
    (C:=C) (fun v hv => by
      rw [Real.norm_eq_abs]
      exact test x y hxy A hA v (abs_le.mpr hv))
    (convex_Icc _ _) (abs_le.mp h₀) (abs_le.mp h)
  rw [add_sub_cancel_left,Real.norm_eq_abs,Real.norm_eq_abs] at q
  linarith [(abs_le.mp q).2,mul_le_of_le_one_right (by linarith : 0 ≤ C) hu]

theorem upper_of_current (d : ℕ) (α β J ε : ℝ) (ha : 2 < α) (hb : 0 < β)
    (hj : 0 ≤ J) (he : 0 < ε) (input : CurrentInput d ha hb hj) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  exact upper_of_drift d α β J ε ha hb hj he (drift_of_current input)

end SpinCut
end
