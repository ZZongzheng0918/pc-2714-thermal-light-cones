open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/- Critical interval estimates. All operator estimates are external. -/
theorem cell_to_interval18 {m n l : ℝ} (hm : 0 ≤ m) (hn : 0 < n)
    (hl : m ≤ l) (hu : l ≤ m*n^8) :
    (l/n^4 + 2*m)^2 ≤ 9*(l*m) := by
  have h0 : 0 ≤ l := hm.trans hl
  have ha : (l/n^4)^2 ≤ l*m := by
    rw [div_pow, ← pow_mul, div_le_iff₀ (by positivity)]
    rw [show (4 * 2 : ℕ) = 8 by decide, mul_assoc l m, pow_two]
    exact mul_le_mul_of_nonneg_left hu h0
  have hb := mul_le_mul_of_nonneg_left hl hm
  nlinarith [sq_nonneg (l/n^4-m)]

theorem short_piece18 {l m : ℝ} (hl : 0 ≤ l) (h : l ≤ m) : l^2 ≤ l*m := by
  nlinarith [mul_le_mul_of_nonneg_left h hl]

theorem interval_join18 {x y a b m : ℝ} (hx : x^2 ≤ a*m) (hy : y^2 ≤ b*m) :
    (x+y)^2 ≤ 2*(a+b)*m := by nlinarith [sq_nonneg (x-y)]

theorem window_slope18 (T n : ℝ) (hn : 0 < n) (ht : 0 < T) :
    (T/n^4/n^4)^2 / (T/n^4) = T/n^12 := by
  field_simp

theorem small_duration18 {T n : ℝ} (ht : 0 ≤ T) (hn : 1 ≤ n) :
    T/n^13 ≤ T/n^12 := by
  exact div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_right₀ hn (by decide))

theorem grid_cost18 (T n : ℝ) (hn : 0 < n) (ht : 0 < T) :
    T*n^4/(T/n^4/n^5) = n^13 := by
  field_simp

theorem moment_tail18 {a b w h : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (h1 : a^2 ≤ b^2 + w^2*h^2) : a ≤ b+w*h := by
  have hl : a^2 ≤ (b+w*h)^2 := by nlinarith [mul_nonneg hb (mul_nonneg hw hh)]
  exact le_of_sq_le_sq hl (by positivity)

theorem floor_transfer18 {X R B x e : ℝ} (hR : 0 ≤ R)
    (he : 0 ≤ e) (hx : 0 ≤ x) (hB : 0 ≤ B)
    (h : x < e ∨ X ≤ B*x) (triv : X ≤ R*x) :
    X ≤ B*x + R*e := by
  rcases h with h|h
  · nlinarith [mul_nonneg hB hx, mul_le_mul_of_nonneg_left h.le hR]
  · nlinarith [mul_nonneg hR he]

theorem abel_weight18 {ι : Type*} (s : Finset ι) (a b c : ι → ℝ)
    (K : ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (h : ∀ i ∈ s, b i ≤ K*c i) :
    (∑ i ∈ s, a i * b i) ≤ K * ∑ i ∈ s, a i * c i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  exact (mul_le_mul_of_nonneg_left (h i hi) (ha i hi)).trans_eq (by ring)

theorem critical_radius18 (T n : ℝ) :
    (T^2*(T/n^4)) = T^3/n^4 := by ring

theorem far_entropy18 (T n : ℝ) (hn : 0 < n) (ht : 0 < T) :
    T^2 / (T*n^4) = T/n^4 := by field_simp

theorem top_factor18 {D : ℝ} {K : ℕ} (hD : 0 ≤ D) (hK : D ≤ 2^K) (j : ℕ) :
    D^j ≤ ((2:ℝ)^K)^j :=
  pow_le_pow_left₀ hD hK j

end SpinCut
end
