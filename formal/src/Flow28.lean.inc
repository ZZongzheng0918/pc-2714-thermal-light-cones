open scoped BigOperators
noncomputable section
namespace Flow28

-- Finite modular labels, with the Gibbs reference including the passive marginal.
theorem negative_part (x : ℝ) : |x| ≤ x + 2*Real.exp (-x) := by
  have hn := Real.add_one_le_exp (-x)
  exact abs_le.mpr ⟨by linarith, by linarith [Real.exp_pos (-x)]⟩

theorem absolute_moment {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (h : ∑ i ∈ s, p i * Real.exp (-x i) ≤ 1) :
    ∑ i ∈ s, p i * |x i| ≤ (∑ i ∈ s, p i * x i)+2 := by
  have k : ∀ i ∈ s, p i * |x i| ≤ p i * x i + 2*(p i * Real.exp (-x i)) := by
    intro i hi
    linarith only [mul_le_mul_of_nonneg_left (negative_part (x i)) (hp i hi)]
  have t := Finset.sum_le_sum k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at t
  linarith

theorem phase_cap {x a : ℝ} (h : |x| ≤ a) (hb : |x| ≤ 2) : x^2 ≤ 2*a := by
  nlinarith [mul_le_mul_of_nonneg_right hb (abs_nonneg x), sq_abs x]

theorem damping {u : ℝ} : 2*|u| ≤ 1+u^2 := by
  nlinarith [sq_nonneg (|u|-1), sq_abs u]

theorem gain_gradient {x y d s t : ℝ}
    (hx : x ≤ d * t) (hy : y ≤ s * t) :
    x+y ≤ (d+s)*t := by linarith

-- Disjoint magnetic blocks. An exceptional contribution is charged by its first moment.
theorem square_truncation {x m M : ℝ} (hx : 0 ≤ x) (hu : x ≤ M)
    (hm : 0 ≤ m) : x^2 ≤ m^2 + 2*M*max (x-m) 0 := by
  rcases le_total x m with h|h
  · rw [max_eq_right (by linarith : x-m ≤ 0)]
    nlinarith
  · rw [max_eq_left (by linarith : 0 ≤ x-m)]
    nlinarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h)]

theorem block_moment {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (m M D : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hn : ∑ i ∈ s, p i = 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hu : ∀ i ∈ s, x i ≤ M)
    (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hd : ∑ i ∈ s, p i*max (x i-m) 0 ≤ D) :
    ∑ i ∈ s, p i*(x i)^2 ≤ m^2 + 2*M*D := by
  have h : ∀ i ∈ s, p i*(x i)^2 ≤ p i*m^2 + (2*M)*(p i*max (x i-m) 0) := by
    intro i hi
    linarith only [mul_le_mul_of_nonneg_left (square_truncation (hx i hi) (hu i hi) hm) (hp i hi)]
  have ht := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hn, one_mul] at ht
  linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*M by positivity)]

theorem block_pair (x y : ℝ) : 2*|x*y| ≤ x^2+y^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]

theorem compensated_current {j j0 x k v g : ℝ}
    (h : x = g-j0+v) (hk : k = j+x) :
    k = g + (j-j0) + v := by linarith

theorem error_bound {j j0 x k v g a b c : ℝ}
    (h : x = g-j0+v) (hk : k = j+x)
    (hg : |g| ≤ a) (hj : |j-j0| ≤ b) (hv : |v| ≤ c) :
    |k| ≤ a+b+c := by
  rw [compensated_current h hk]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hg hj)) hv)

theorem residual_pairing {r f a b : ℝ} (hf : 0 ≤ f) (ha : 0 ≤ a)
    (hr : r ≤ a) (hg : f ≤ b) : r*f ≤ a*b :=
  (mul_le_mul_of_nonneg_right hr hf).trans (mul_le_mul_of_nonneg_left hg ha)

-- Convolution with a decreasing comparison profile.
theorem smear_derivative {D A e : ℝ} (h : |A+D| ≤ D/2+e) :
    D ≤ -2*A+2*e := by linarith [(abs_le.mp h).2]

theorem drift {D A j c v e : ℝ} (hv : 0 ≤ v) (hd : D ≤ -2*A+2*e)
    (hj : j ≤ c+v*D) : j+2*v*A ≤ c+2*v*e := by
  linarith [mul_le_mul_of_nonneg_left hd hv]

theorem velocity_endpoint {a b c d r e : ℝ}
    (ha : a ≤ b+e) (hb : b ≤ c+r) (hc : c ≤ d+e) :
    a-d ≤ r+2*e := by linarith

theorem order_strip {x y a D C : ℝ} (h : |x-y| ≤ a*(D+C))
    (hx : a*(D+C) ≤ x/2) : x/2 ≤ y := by
  linarith [(abs_le.mp h).2]

theorem threshold_integral {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (A : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, |f i| ≤ A) :
    |∑ i ∈ s, w i*f i| ≤ (∑ i ∈ s, w i)*A := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul, abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)

theorem entropy_tail {j d r e c : ℝ} (hd : d ≤ 2*j/r) (hr : 0 < r)
    (hj : j ≤ c*d + e) (hc : 0 ≤ c) (hv : 4*c ≤ r)
    (hp : 0 ≤ j) : j ≤ 2*e := by
  have h0 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mp hd) hc
  apply le_of_mul_le_mul_right _ hr
  linarith [mul_le_mul_of_nonneg_right hj hr.le, mul_le_mul_of_nonneg_left hv hp]

theorem spectral_absorb {a x y z : ℝ}
    (ha : a ≤ x+y+z) (hx : 4*x ≤ a) (hy : 4*y ≤ a) : a ≤ 2*z := by
  linarith

theorem pressure_from_cost {x lam D a b : ℝ} (hl : 0 ≤ lam)
    (hx : x ≤ a+b*D) (hd : 0 ≤ D) (h : lam*b ≤ 1) :
    lam*x-D ≤ lam*a := by
  linarith [mul_le_mul_of_nonneg_left hx hl, mul_le_mul_of_nonneg_right h hd]

-- Weighted tangent term, finite-range radius and physical radius balance.
theorem power_balance (k : ℝ) :
    ((4:ℝ)/3)/2 + 1 = 5/3 ∧
    (2:ℝ) - 3*(4/3)/2 = 0 ∧
    (5:ℝ)/3 - 4/3 < 1/2 ∧
    (1:ℝ) / (1+2/3) = 3/5 ∧
    (3:ℝ)/(3+3/2) = 2/3 ∧
    ((3+k)*(1:ℝ)/(3+k) = 1 ∨ k = -3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  by_cases h : 3+k = 0
  · right
    linarith
  · left
    rw [mul_one]
    exact div_self h

end Flow28
end
