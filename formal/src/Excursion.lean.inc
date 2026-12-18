open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/- Endpoint and signed-integral estimates. The input inequalities
   are hypotheses, not declarations about the matrix evolution. -/
theorem slope_ceiling17 {f g d M h : ℝ} (hh : 0 < h)
    (h1 : h*d ≤ g-f) (h2 : g-f ≤ M) : d ≤ M/h := by
  rw [le_div_iff₀ hh, mul_comm]
  exact h1.trans h2

theorem signed_arc17 {a b x y z L F D : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ L) (ha' : a ≤ L) (hb' : 0 ≤ b)
    (hy : |y| ≤ F) (hz : 0 ≤ z) (hd : z ≤ D)
    (h : b-a = x+y-z) : |x| ≤ L+F+D := by
  obtain ⟨u,v⟩ := abs_le.mp hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sum_signed17 {ι : Type*} (s : Finset ι) (x b : ι → ℝ)
    (h : ∀ i ∈ s, |x i| ≤ b i) :
    |∑ i ∈ s, x i| ≤ ∑ i ∈ s, b i :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

theorem log_loss17 {r : ℝ} (hr : 0 < r) :
    r * Real.log r⁻¹ ≤ 1-r := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (inv_pos.mpr hr)) hr.le
  rwa [mul_sub, mul_inv_cancel₀ hr.ne', mul_one] at h

theorem branch_loss17 {r L : ℝ} (hr : 0 < r) (hc : r ≤ 1) (hL : 0 ≤ L) :
    r*(L+Real.log r⁻¹) ≤ L+1 := by
  nlinarith [log_loss17 hr, mul_le_mul_of_nonneg_right hc hL]

theorem far_scale17 {T R a : ℝ} (hr : 0 < R) (h : T ≤ R) (ha : 0 ≤ a) :
    T * (a/R) ≤ a := by
  rw [← mul_div_assoc, div_le_iff₀ hr, mul_comm T]
  exact mul_le_mul_of_nonneg_left h ha

theorem weighted_abs17 {x r c L : ℝ} (hr : 0 < r) (hc : r ≤ 1)
    (hL : 0 ≤ L) (h : 0 ≤ c) (hx : |x| ≤ c*(L+Real.log r⁻¹)) :
    |r*x| ≤ c*(L+1) := by
  rw [abs_mul, abs_of_pos hr]
  calc
    _ ≤ r * (c*(L+Real.log r⁻¹)) := mul_le_mul_of_nonneg_left hx hr.le
    _ = c*(r*(L+Real.log r⁻¹)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (branch_loss17 hr hc hL) h

theorem moving_clamp17 (x y : ℝ) (h : x ≤ y) : max 0 x ≤ max 0 y :=
  max_le_max le_rfl h

theorem taper_bound17 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a+b)^k ≤ 2^k * (a^k + b^k) := by
  rcases le_total a b with h|h
  · have hu := pow_le_pow_left₀ (add_nonneg ha hb) (show a+b ≤ 2*b by linarith) k
    rw [mul_pow] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (pow_nonneg ha k)) (by positivity))
  · have hu := pow_le_pow_left₀ (add_nonneg ha hb) (show a+b ≤ 2*a by linarith) k
    rw [mul_pow] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (pow_nonneg hb k)) (by positivity))

theorem drop_grid17 {ι : Type*} (s : Finset ι) (m φ b : ι → ℝ) (a k : ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (h : ∀ i ∈ s, b i ≤ a * φ i + k) :
    ∑ i ∈ s, m i * b i ≤ a * (∑ i ∈ s, m i * φ i) + k * (∑ i ∈ s, m i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  exact (mul_le_mul_of_nonneg_left (h i hi) (hm i hi)).trans_eq (by ring)

theorem shift_flux17 {x y d v E : ℝ} (hv : 0 ≤ v) (h : |y-d| ≤ E)
    (hs : x = -v*y) : x ≤ -v*d + v*E := by
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp h).1 hv
  nlinarith

theorem smooth_jump17 {a b e : ℝ} (he : 0 ≤ e) (h : a ≤ b + e) :
    max 0 a ≤ max 0 b + e := by
  apply max_le
  · exact add_nonneg (le_max_left _ _) he
  · exact h.trans (add_le_add_left (le_max_right _ _) _)

end SpinCut
end
