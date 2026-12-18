open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
theorem tail_cell (u v s b p q R : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) (hr : 0 < R)
    (hp : p = q+(v-u)*s) (hb : b = p+u*s) :
    |s| * |v-u| ≤
      ((R^2/(R+u)-u*p^2/R^2) - (R^2/(R+v)-v*q^2/R^2)) +
      (v-u)*s^2 + (v-u)*b^2/R^2 := by
  have h := tail_square_identity u v s b p q hp hb
  have h1 : (v-u)*((u^2+u*v+v^2)/3*s^2) ≤ (v-u)*b^2 - (u*p^2-v*q^2) := by
    rw [h]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (by nlinarith [sq_nonneg (p+q)]))) (sub_nonneg.mpr hv)
  rw [abs_of_nonneg (sub_nonneg.mpr hv), mul_comm]
  apply (tail_cell_young u v s R hu hv hr).trans
  have z := div_le_div_of_nonneg_right h1 (sq_nonneg R)
  rw [sub_div, sub_div] at z
  linarith only [z]

theorem freq_square_bound (a x : ℕ → ℝ) {N : ℕ} (hx : gridOrdered x N)
    {R : ℝ} (hr : 0 < R) :
    freqCost a x N ≤ R + tailSquare x (freqTail a N) N +
      tailSquare x (torqueTail a x N) N / R^2 := by
  let P := tailPrimitive a x N
  let G := fun i => R^2/(R+x i) - x i * P i ^ 2 / R^2
  have hN : 0 ≤ x N := by
    cases N with
    | zero => exact le_of_eq hx.1.symm
    | succ k => exact (hx.2 k (by omega)).1.trans (hx.2 k (by omega)).2
  have g0 : G 0 = R := by
    dsimp [G]
    rw [hx.1]
    field_simp
    ring
  have gn : 0 ≤ G N := by
    simp only [G, P, tailPrimitive, torqueTail, freqTail_last, mul_zero, sub_zero]
    simp
    positivity
  have hg : ∑ i ∈ Finset.range N, (G i - G (i+1)) ≤ R := by
    rw [Finset.sum_range_sub', g0]
    exact sub_le_self _ gn
  apply le_trans _ (add_le_add_left (add_le_add_left hg _) _)
  unfold tailSquare freqCost pairCost
  rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  exact tail_cell (x i) (x (i+1)) (freqTail a N i) (torqueTail a x N i)
    (P i) (P (i+1)) R (hx.2 i h).1 (hx.2 i h).2 hr
    (tail_primitive_step a x h) (by simp [P,tailPrimitive])

end SpinCut
end
