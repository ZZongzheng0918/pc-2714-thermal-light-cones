open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
theorem prefix_contr (W : Slice n d) (z : HS n d) :
    ‖project W z‖ ≤ ‖z‖ := W.norm_starProjection_apply_le z

theorem split_vec (W : Slice n d) (z : HS n d) :
    project W z + (1-project W) z = z := by
  rw [_root_.sub_apply, one_apply_eq_self]
  abel

/-- A window's cost telescopes up to an inclusion defect, even if the
    two subspaces have no exact inclusion. -/
theorem window_energy (U W : Slice n d) (z : HS n d) :
    ‖(1-project U) (project W z)‖^2 ≤
      ‖project W z‖^2 - ‖project U z‖^2 +
        2 * ‖z‖ * ‖project U ((1-project W) z)‖ := by
  have eq := split_energy U (project W z)
  have lt₁ := prefix_contr U z
  have lt₂ := (prefix_contr U (project W z)).trans (prefix_contr W z)
  have eq' := congrArg (project U) (split_vec W z)
  rw [map_add] at eq'
  have tri := norm_add_le (project U (project W z)) (project U ((1-project W) z))
  rw [eq'] at tri
  have t : ‖project U z‖^2 - ‖project U (project W z)‖^2 ≤
      2 * ‖z‖ * ‖project U ((1-project W) z)‖ := by
    rw [sq_sub_sq, mul_comm (‖project U z‖ + _), mul_comm (2 * ‖z‖)]
    exact mul_le_mul (by linarith only [tri]) (by linarith only [lt₁, lt₂])
      (by positivity) (by positivity)
  linarith only [eq, t]

theorem shift_mass (g : ℕ → ℝ) (N h : ℕ) (b : ℝ)
    (pos : ∀ j, 0 ≤ g j) (bd : ∀ j, g j ≤ b) :
    (∑ j ∈ Finset.range N, (g (h+j) - g j)) ≤ h * b := by
  have e := Finset.sum_range_add g h N
  rw [Nat.add_comm h N, Finset.sum_range_add] at e
  have p : 0 ≤ ∑ j ∈ Finset.range h, g j := Finset.sum_nonneg (fun i _ => pos i)
  have u := Finset.sum_le_sum (s:=Finset.range h)
    (f:=fun i => g (N+i)) (g:=fun _ => b) (fun i _ => bd _)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at u
  rw [Finset.sum_sub_distrib]
  linarith only [e,p,u]

theorem window_average (V : ℕ → Slice n d) (z : HS n d) (N h : ℕ) (a : ℝ)
    (leak : ∀ j < N, ‖project (V j) ((1-project (V (h+j))) z)‖ ≤ a * ‖z‖) :
    (∑ j ∈ Finset.range N, ‖(1-project (V j)) (project (V (h+j)) z)‖^2)
      ≤ (h + 2 * (N : ℝ) * a) * ‖z‖^2 := by
  have s := shift_mass (fun j => ‖project (V j) z‖^2) N h (‖z‖^2)
    (fun _ => sq_nonneg _) (fun j => pow_le_pow_left₀ (norm_nonneg _) (prefix_contr _ _) 2)
  have e (j : ℕ) (hj : j ∈ Finset.range N) :
      ‖(1-project (V j)) (project (V (h+j)) z)‖^2 ≤
        (‖project (V (h+j)) z‖^2 - ‖project (V j) z‖^2) + 2 * ‖z‖ * (a * ‖z‖) :=
    (window_energy _ _ _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (leak j (Finset.mem_range.mp hj)) (by positivity)))
  have out := Finset.sum_le_sum e
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at out
  linarith only [s,out]

/-- Two radii. The distant vector is measured with the larger radius.
    The other input only pays for mass in the intervening window. -/
theorem two_radii (U W : Slice n d) (z : HS n d) (D : Act n d)
    (a b c e : ℝ)
    (near : ‖D ((1-project U) (project W z))‖ ≤
       a * ‖(1-project U) (project W z)‖ + e)
    (far : ‖D ((1-project W) z)‖ ≤ b * ‖z‖)
    (leak : ‖D (project U ((1-project W) z))‖ ≤ c * ‖z‖) :
    ‖D ((1-project U) z)‖ ≤
      (a * ‖(1-project U) (project W z)‖ + e) + (b+c) * ‖z‖ := by
  have decomp : D ((1-project U) z) = D ((1-project U) (project W z)) +
      (D ((1-project W) z) - D (project U ((1-project W) z))) := by
    rw [← map_sub, ← map_add]
    congr 1
    have p := congrArg ((1 : Act n d)-project U) (split_vec W z)
    rw [map_add] at p
    nth_rw 1 [← p]
    rw [_root_.sub_apply (1 : Act n d) (project U) ((1-project W) z),
      one_apply_eq_self]
  rw [decomp, add_mul]
  exact (norm_add_le _ _).trans (add_le_add near ((norm_sub_le _ _).trans
    (add_le_add far leak)))

end SpinCut
end
