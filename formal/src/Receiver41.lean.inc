noncomputable section
namespace Receiver41

theorem static_cancel {A : Type*} [Ring A] (x y z : A)
    (h : x*y=y*x) (g : x*z=z*x) : z*x*y - z*y*x = 0 ∧ x*z*y=z*x*y := by
  constructor
  · rw [mul_assoc, h, ← mul_assoc, sub_self]
  · rw [g]

theorem defect_split {A : Type*} [Ring A] (x y z : A) :
    x*y*z-z*y*x=(x*y-y*x)*z+y*(x*z-z*x)+(y*z-z*y)*x := by noncomm_ring

theorem variation {A : Type*} [Ring A] (k u v : A) :
    v + u*k - k*u = (v-k*u)+u*k := by abel

theorem triple_defect {A : Type*} [Ring A] (p q r : A) :
    (1-r)*(q-p) = (1-r)*q-(1-r)*p := by rw [mul_sub]

theorem right_window {A : Type*} [Ring A] (p q : A) :
    q-p-q*(1-p) = -(1-q)*p := by noncomm_ring

theorem left_window {A : Type*} [Ring A] (p q : A) :
    q-p-(1-p)*q = -p*(1-q) := by noncomm_ring

theorem receiver_shell {A : Type*} [Ring A] (a b c d : A) :
    (a-b)-(c-d)=(a-c)+(d-b) := by abel

theorem near_filter {A : Type*} [Ring A] (k u q : A) :
    q*(k*u-u*k) = q*k*u-q*u*k := by noncomm_ring

theorem two_sides {A : Type*} [Ring A] (p q a : A) :
    q*a*p-q*a = -q*a*(1-p) := by noncomm_ring

theorem shift_weight (x y z : ℝ) : (x-z)-(y-z)=x-y := by ring

theorem spline_gain (x y z : ℝ) : 2*x-y=2*z+(2*(x-z)-y) := by ring

theorem moment_tail {p q k : ℝ} (hp : 0 ≤ p)
    (h : p ≤ k*q) : p^2 ≤ (k*q)^2 := by
  nlinarith

theorem square_budget {a b c r : ℝ} (h : a ≤ b+c) (ha : 0 ≤ a)
    (hbc : b^2+c^2 ≤ r) : a^2 ≤ 2*r := by
  nlinarith [sq_nonneg (b-c)]

theorem square_sum_two (a b x y : ℝ) :
    (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  nlinarith [sq_nonneg (a*y-b*x)]

theorem shell_orthogonality {x y c : ℝ} (h : 0 ≤ c) :
    2*c*x*y ≤ c*x^2+c*y^2 := by
  nlinarith [mul_nonneg h (sq_nonneg (x-y))]

theorem weighted_geometric (n : ℕ) (q : ℝ) :
    (1-q)*(∑ i ∈ Finset.range n, q^i) = 1-q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem small_block {x p a b : ℝ} (hx : x^2 ≤ a*p) (hp : 0 ≤ p)
    (ha : a ≤ b) : x^2 ≤ b*p := le_trans hx (mul_le_mul_of_nonneg_right ha hp)

theorem averaged_cut {n t c j : ℝ} (hn : 0 < n) (ht : 0 < t)
    (h : n*j ≤ c) (hw : c*t ≤ n*(2/25)) : t*j ≤ 2/25 := by
  apply le_of_mul_le_mul_left _ hn
  nlinarith [mul_le_mul_of_nonneg_right h ht.le]

theorem receiver_lower {w c x a : ℝ} (hw : 2*c ≤ w) (hw' : 0 ≤ w)
    (hx : w ≤ c+x) (ha : x^2 ≤ a) : w^2 ≤ 4*a := by
  nlinarith

theorem scale_mass {a m n : ℝ} (h : a ≤ m*n)
    (hm : 0 < m) : a/m ≤ n := by
  rw [div_le_iff₀ hm]
  nlinarith

theorem endpoint_margin : (2/25 : ℝ) < 9 / (32 * Real.pi) := by
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < 32 * Real.pi)]
  linarith [Real.pi_lt_four, Real.pi_lt_d2]

end Receiver41
end
