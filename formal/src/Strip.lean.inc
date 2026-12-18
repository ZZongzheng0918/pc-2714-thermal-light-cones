open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
/-- The magnitude of the unclipped probability flux through one cut. -/
def flux (H : SpinMatrix n d) (V : ℕ → Slice n d) (z : HS n d) (i : ℕ) : ℝ :=
  let Q := 1 - project (V i)
  |2 * inner ℝ (Q z) (Q (velocity H z))|

def variation (H : SpinMatrix n d) (V : ℕ → Slice n d) (I : Finset ℕ) (z : HS n d) :=
  ∑ i ∈ I, flux H V z i

theorem flux_nonneg (V : ℕ → Slice n d) (z : HS n d) (i : ℕ) :
    0 ≤ flux H V z i := abs_nonneg _

theorem slope_bound (δ : ℝ) (hd : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q : ℝ, |deriv (threshold δ) q| ≤ D := by
  have cd : ContDiff ℝ 1 (threshold δ) := by
    unfold threshold
    have h : ContDiff ℝ 1 Real.smoothTransition :=
      Real.smoothTransition.contDiff (n:=1)
    fun_prop
  obtain ⟨q, _, hq⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show δ^2 ≤ 4*δ^2 by nlinarith [sq_nonneg δ]))
    (cd.continuous_deriv (by simp)).abs.continuousOn
  refine ⟨_, abs_nonneg (deriv (threshold δ) q), fun u => ?_⟩
  by_cases hu : u < δ^2 ∨ 4*δ^2 < u
  · rw [quiet_threshold hd hu, abs_zero]
    exact abs_nonneg _
  push Not at hu
  exact hq hu

theorem current_le_variation {δ D : ℝ} (bound : ∀ q : ℝ, |deriv (threshold δ) q| ≤ D)
    (H : SpinMatrix n d) (V : ℕ → Slice n d) (m : ℕ) (z : HS n d) :
    |current H V m δ z| ≤ D * variation H (fun i => V (m+i)) (Finset.range m) z := by
  unfold current variation
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  dsimp only [flux]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (bound _) (abs_nonneg _)

theorem split_energy (W : Slice n d) (z : HS n d) :
    ‖project W z‖^2 + ‖(1-project W) z‖^2 = ‖z‖^2 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection z W
  rw [Submodule.starProjection_orthogonal] at h
  exact h.symm

/-- Disjoint omitted strips let us charge at most one copy of the parent. -/
theorem strip_charge (H : SpinMatrix n d) (V : ℕ → Slice n d) (z : HS n d)
    (I J : Finset ℕ) (g : ℕ → Finset ℕ)
    (hsub : ∀ j ∈ J, g j ⊆ I)
    (hdis : (J : Set ℕ).PairwiseDisjoint g) :
    ∑ j ∈ J, variation H V (g j) z ≤ variation H V I z := by
  unfold variation
  rw [← Finset.sum_biUnion hdis]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hsub)
    (fun i _ _ => flux_nonneg _ _ _)

/-- For each admissible separator, only the change outside its strip is charged. -/
theorem split_flux (H : SpinMatrix n d) (V : ℕ → Slice n d) (z : HS n d)
    (I S T G : Finset ℕ) (W : Slice n d)
    (cover : I ⊆ (S ∪ T) ∪ G)
    (err : ℕ → ℝ)
    (left : ∀ i ∈ S, flux H V z i ≤ flux H V (project W z) i + err i)
    (right : ∀ i ∈ T, flux H V z i ≤ flux H V ((1-project W) z) i + err i) :
    variation H V I z ≤ variation H V S (project W z) +
      variation H V T ((1-project W) z) + (∑ i ∈ S, err i) + (∑ i ∈ T, err i) +
      variation H V G z := by
  have u (a b : Finset ℕ) :
      variation H V (a ∪ b) z ≤ variation H V a z + variation H V b z := by
    unfold variation
    exact (le_add_of_nonneg_right (Finset.sum_nonneg
      (s := a ∩ b) (fun i _ => flux_nonneg (H:=H) V z i))).trans
      Finset.sum_union_inter.le
  have m : variation H V I z ≤ variation H V ((S ∪ T) ∪ G) z :=
    Finset.sum_le_sum_of_subset_of_nonneg cover (fun i _ _ => flux_nonneg _ _ _)
  have l := Finset.sum_le_sum left
  have r := Finset.sum_le_sum right
  rw [Finset.sum_add_distrib] at l r
  have a := u (S ∪ T) G
  have b := u S T
  unfold variation at *
  linarith only [m, a, b, l, r]

end SpinCut
end
