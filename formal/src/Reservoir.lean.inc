open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/- Double expansion and the interval threshold. -/
theorem contact_exponent19 {L g k s t : ℝ} (hL : 0 < L)
    (hw : k = g*s*L^2) : t*(k/L^3+1/L) = t*(g*s+1)/L := by
  rw [hw]
  field_simp

theorem double_cost19 {a b p r x y : ℝ} (ha : 0 ≤ a) (hx : x ≤ a*y + r)
    (hy : y ≤ b*p + r) : x ≤ a*b*p + (1+a)*r := by
  nlinarith [mul_le_mul_of_nonneg_left hy ha]

theorem product_history19 {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, f i * g j = (∑ i ∈ s, f i)*(∑ j ∈ t, g j) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem weighted_cutoff19 {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (a : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, a ≤ g i) :
    a*(∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i*f i :=
  witness_markov19 s f g a hf hg

theorem frame_error19 {x y a : ℝ} (hy : 0 ≤ y)
    (ha : 0 ≤ a) (h : x^2 ≤ y^2 + a^2) : x ≤ y+a := by
  nlinarith [mul_nonneg hy ha]

theorem area_scale19 {T g : ℝ} (ht : 0 < T) (hg : 0 < g) :
    T^2/(T/g^3) = T*g^3 := by field_simp

theorem cube_ratio19 {T g : ℝ} (ht : 0 < T) (hg : 0 < g) :
    (T/g^3)/T = (1/g)^3 := by field_simp

theorem two_point_outlier19 {x m d p : ℝ} (h : x ≤ m*d + d^2*p)
    (hp : d*p ≤ m) (hd : 0 ≤ d) : x ≤ 2*m*d := by
  nlinarith [mul_le_mul_of_nonneg_left hp hd]

theorem tail_on_subinterval19 {m d r : ℝ} (hm : 0 < m) (hd : m ≤ d)
    (hr : 0 ≤ r) (h : r^2 = m*d) : m ≤ r := by
  nlinarith [mul_le_mul_of_nonneg_left hd hm.le]

theorem half_margin19 {x y r e : ℝ} (h : |x-y| ≤ e) (he : e ≤ r/2)
    (hy : |y| ≤ r/2) : |x| ≤ r := by
  have ht := abs_add_le (x-y) y
  rw [sub_add_cancel] at ht
  linarith

theorem interval_dyadic19 {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {m M : ℝ}
    (hm : 0 ≤ m) (h : ∀ i ∈ s, a i ≤ m*b i) (hb : ∑ i ∈ s, b i ≤ M) :
    ∑ i ∈ s, a i ≤ m*M := by
  apply (Finset.sum_le_sum h).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hb hm

theorem kernel_join19 {a b x y : ℝ} (h : 0 ≤ a*b)
    (hx : x^2 ≤ a^2) (hy : y^2 ≤ b^2) : (x+y)^2 ≤ (a+b)^2 := by
  have hab : x*y ≤ a*b := by
    have hs := mul_le_mul hx hy (sq_nonneg _) (sq_nonneg _)
    nlinarith [sq_nonneg (x*y-a*b)]
  nlinarith

theorem buffer_scale19 {T m k : ℝ} (hm : 0 < m) :
    k*m*(T^2/m) = k*T^2 := by field_simp

theorem positive_insertion19 {x y b c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : x ≤ c*y) (hb : y ≤ b) : 0 ≤ c*b ∧ x ≤ c*b := by
  exact ⟨mul_nonneg hc (hy.trans hb), h.trans (mul_le_mul_of_nonneg_left hb hc)⟩

theorem poisson_superposition19 {ι : Type*} (s : Finset ι) (w p : ι → ℝ)
    (a : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, p i ≤ a) :
    ∑ i ∈ s, w i*p i ≤ (∑ i ∈ s, w i)*a := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hp i hi) (hw i hi)

theorem grid_norming19 {p v d e : ℝ} (hp : p ≤ v + d*p + e)
    (hd : d ≤ 1/2) (h : 0 ≤ p) : p ≤ 2*(v+e) := by
  nlinarith [mul_le_mul_of_nonneg_right hd h]

theorem mask_leak19 {x y a : ℝ} (h : x ≤ y+a) (hx : 0 ≤ x) :
    x^2 ≤ 2*(y^2+a^2) := by
  have h1 := pow_le_pow_left₀ hx h 2
  nlinarith [sq_nonneg (y-a)]

end SpinCut
end
