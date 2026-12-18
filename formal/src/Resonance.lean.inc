open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

theorem centered_product16 (x y a b : ℝ) :
    x*y = (x-a)*(y-b) + b*x + a*y - a*b := by ring

theorem centered_tensor16 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → κ → ℝ) (v : ι → ℝ) (s : κ → ℝ)
    (hv : ∀ i, v i ≤ 1) (hs : ∀ j, s j ≤ 1)
    (hn : ∀ j, 0 ≤ s j) :
    (∑ i, ∑ j, (w i j)^2 * v i * s j) ≤ ∑ i, ∑ j, (w i j)^2 := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  calc
    (w i j)^2 * v i * s j ≤ (w i j)^2 * 1 * s j := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hv i) (sq_nonneg _)) (hn j)
    _ ≤ (w i j)^2 := by
      rw [mul_one]
      exact mul_le_of_le_one_right (sq_nonneg _) (hs j)

theorem resonance_low16 {h t : ℝ} (hh : 0 < h) (ht : 1 ≤ 2*h*t) :
    t/4 ≤ t/2 + Real.sin (4*h*t)/(8*h) := by
  have hx : -(t/4) ≤ Real.sin (4*h*t)/(8*h) := by
    rw [le_div_iff₀ (by positivity : 0 < 8*h)]
    nlinarith [Real.neg_one_le_sin (4*h*t)]
  linarith

theorem mean_shift16 {m a x E : ℝ} (hm : 0 < m) (ha : 0 ≤ a)
    (hx : m*a/2 - E ≤ x) (he : E ≤ m*a/4) :
    m*a/4 ≤ x ∧ 0 ≤ x := by
  constructor <;> nlinarith [mul_nonneg hm.le ha]

theorem rare_transfer16 {x y e a : ℝ}
    (hs : |x-y| ≤ e) (hy : a ≤ y) : a-e ≤ x := by
  linarith [(abs_le.mp hs).1]

theorem smoothed_event16 {x y t e : ℝ}
    (h : x ≤ t + e) (hy : y ≤ x) : y-e ≤ t := by linarith

theorem source_exponent16 (u : ℝ) :
    2*u ≤ 1-2*u ↔ u ≤ 1/4 := by constructor <;> intro h <;> linarith

theorem moving_sum_obstruction16 {ι : Type*} (I : Finset ι)
    (x : ι → ℝ) (c : ℝ) (h : ∀ i ∈ I, c ≤ x i) :
    (I.card:ℝ)*c ≤ ∑ i ∈ I, x i := by
  simpa using (Finset.sum_le_sum h : (∑ _i ∈ I, c) ≤ ∑ i ∈ I, x i)

end SpinCut
end
