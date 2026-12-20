noncomputable section
namespace Windows33

-- Averages on disjoint small boxes and their use inside a larger window.
theorem box_cauchy {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) a

theorem window_scale {k d r t e b : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hr : k*d ≤ r) (hb : b ≤ d*t*e^2) :
    k*b ≤ r*t*e^2 := by
  calc
    k*b ≤ k*(d*t*e^2) := mul_le_mul_of_nonneg_left hb hk
    _ = k*d*(t*e^2) := by ring
    _ ≤ r*(t*e^2) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = r*t*e^2 := by ring

theorem short_end {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) :
    (min r d)^2 ≤ r*d := by
  rcases le_total r d with h | h
  · rw [min_eq_left h, pow_two]
    exact mul_le_mul_of_nonneg_left h hr
  · rw [min_eq_right h, pow_two]
    exact mul_le_mul_of_nonneg_right h hd

theorem combine_windows {a b c : ℝ} :
    (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

theorem signed_selection {p u v x k : ℝ}
    (h : p*u + (1-p)*v ≤ x+k) :
    u-x ≤ k+(1-p)*(u-v) := by linarith

theorem lost_mass {p : ℝ} (hp : 0 < p) : 1-p ≤ -Real.log p := by
  linarith [Real.log_le_sub_one_of_pos hp]

theorem selected_cost {p u v x k b : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hb : 0 ≤ b) (hu : u ≤ b) (hv : 0 ≤ v)
    (h : p*u+(1-p)*v ≤ x+k) :
    u-x ≤ k+b*(-Real.log p) := by
  have h1 := mul_le_mul_of_nonneg_left (show u-v ≤ b by linarith) (sub_nonneg.mpr hp')
  have h2 := mul_le_mul_of_nonneg_right (lost_mass hp) hb
  linarith [signed_selection h]

theorem path_budget (d a e : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, d (i+1)-d i + a i ≤ e i) :
    d n - d 0 + ∑ i ∈ Finset.range n, a i ≤ ∑ i ∈ Finset.range n, e i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem prefix_weight {p a b : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (h : a ≤ b) : a*(-Real.log p) ≤ b*(-Real.log p) :=
  mul_le_mul_of_nonneg_right h (neg_nonneg.mpr (Real.log_nonpos hp.le hp'))

theorem branch_product {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    -Real.log (p*q) = -Real.log p + -Real.log q := by
  rw [Real.log_mul hp.ne' hq.ne']
  ring

-- Split the common label integral into low and high labels.
theorem low_pair {x y c g z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : g ≤ c*z) : x*y*g ≤ x*z*(y*c) := by
  calc
    _ ≤ x*y*(c*z) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem high_pair {x y n c : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ c) :
    2*x*y*(c*n) ≤ c*(n*x^2+n*y^2) := by
  have h := mul_nonneg (mul_nonneg hn hc) (sq_nonneg (x-y))
  nlinarith

theorem balance_delay : (2:ℝ)*(10/11)-14/11 = 6/11 := by norm_num
theorem balance_matching : (1:ℝ)+2/11-3/11 = 10/11 := by norm_num
theorem gain_low : ((1:ℝ) - (14/11)/2)/2 = 2/11 := by norm_num
theorem gain_high : (1:ℝ)-3/4*(14/11-6/11)-3/11 = 2/11 := by norm_num

theorem strict_carry {v : ℝ} (h : 3/11 < v) :
    2*(10/11) - (1+v) < 6/11 := by linarith

theorem strict_low {v : ℝ} (h : 3/11 < v) :
    (1-(1+v)/2)/2 < 2/11 := by linarith

theorem strict_high {v : ℝ} (h : 3/11 < v) :
    1-3/4*(1+v-6/11)-3/11 < 2/11 := by linarith

theorem window_join : (1:ℝ) + 3/25 - 3/11 < 43/50 := by norm_num
theorem fast_cloud : (43:ℝ)/50 + (4/5)/2 < 14/11 := by norm_num
theorem shorter_gain : (43:ℝ)/50 + (35/100)*(34/100) + 4/5 - 14/11 < 52/100 := by norm_num
theorem outer_saving : (1:ℝ) + 2/11 < 14/11 := by norm_num
theorem clipped_limit : (1:ℝ) + (6/11)/2 = 14/11 := by norm_num

theorem profile_child {x y u : ℝ} (hu : 1 ≤ u) (hy : 0 ≤ y) :
    x + y ≤ x + u*y := by nlinarith

theorem profile_merge {a b x y : ℝ} (ha : a ≤ x) (hb : b ≤ y) :
    a+b ≤ x+y := add_le_add ha hb

theorem limiting_power : (2:ℝ)/(3+11/3) = 3/10 := by norm_num
theorem example_power : (2:ℝ)/(3+18/5) = 10/33 := by norm_num
theorem strict_threshold {q : ℝ} (hq : 0 < q) (h : q < 11/3) :
    (3:ℝ)/10 < 2/(3+q) := by
  rw [lt_div_iff₀ (by linarith : 0 < 3+q)]
  linarith

end Windows33
end
