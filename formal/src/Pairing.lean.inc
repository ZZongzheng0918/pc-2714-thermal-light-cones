open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

section
variable {F : Type*} [NormedAddCommGroup F]

theorem pair_even14 (x : ℕ → F) (b : ℕ) :
    (∑ k ∈ Finset.range b, (x k + x (b+k))) = ∑ k ∈ Finset.range (2*b), x k := by
  rw [Finset.sum_add_distrib, two_mul, Finset.sum_range_add]

theorem pair_odd14 (x : ℕ → F) (b : ℕ) :
    (∑ k ∈ Finset.range (b+1), (x k + x (b+k))) =
    (∑ k ∈ Finset.range (2*b+1), x k) + x b := by
  rw [Finset.sum_add_distrib, Finset.sum_range_succ x b,
      show 2*b+1 = b+(b+1) by omega, Finset.sum_range_add x b (b+1)]
  abel

theorem no_exchange14 (a : ℕ → F) (n : ℕ) (e : ℝ) (h : a 0 = 0)
    (hs : ∀ k < n, ‖a (k+1)-a k‖ ≤ e) :
    ‖a n‖ ≤ (n:ℝ)*e := by
  simpa [h] using relay_error13 n e a hs

theorem delayed_error14 (y z : F) (b u v : ℝ)
    (h : ‖y - z‖ ≤ b) (hy : ‖z‖ ≤ u + v) :
    ‖y‖ ≤ u + v + b := by
  linarith [norm_sub_norm_le y z]

theorem corr_sq14 (x y : ℝ) :
    |x*y| ≤ (x^2 + y^2)/2 := by
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y)]

theorem profile_split14 (x F0 u v : ℝ)
    (hx : x ≤ u+F0) (hy : x ≤ v) (hF : 0 ≤ F0) :
    x ≤ min u v + F0 := by
  rcases le_total u v with h|h
  · simpa [min_eq_left h] using hx
  · rw [min_eq_right h]
    linarith

theorem midway_errors14 (a b s e f : ℝ)
    (hs : 0 ≤ s) (hu : s ≤ 1) (ha : a ≤ s+e)
    (hb : b ≤ s*a+f) (he : 0 ≤ e) :
    b ≤ s^2+e+f := by
  nlinarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_right hu he]

end

end SpinCut
end
