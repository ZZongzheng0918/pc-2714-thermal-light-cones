noncomputable section
namespace Current38

def hat (x : ℝ) := max 0 (1-|x|)

def ramp (x : ℝ) := hat (x-1) - hat (x+1)

theorem hat_left {x : ℝ} (h : x ≤ -1) : hat x = 0 := by
  unfold hat
  rw [abs_of_nonpos (by linarith : x ≤ 0), max_eq_left (by linarith)]

theorem hat_right {x : ℝ} (h : 1 ≤ x) : hat x = 0 := by
  unfold hat
  rw [abs_of_nonneg (by linarith : 0 ≤ x), max_eq_left (by linarith)]

theorem hat_up {x : ℝ} (h : -1 ≤ x) (g : x ≤ 0) : hat x = 1+x := by
  unfold hat
  rw [abs_of_nonpos g, max_eq_right (by linarith)]
  ring

theorem hat_down {x : ℝ} (h : 0 ≤ x) (g : x ≤ 1) : hat x = 1-x := by
  unfold hat
  rw [abs_of_nonneg h, max_eq_right (by linarith)]

theorem hat_even (x : ℝ) : hat (-x) = hat x := by simp [hat]

theorem ramp_odd (x : ℝ) : ramp (-x) = -ramp x := by
  unfold ramp
  rw [show -x-1 = -(x+1) by ring, show -x+1 = -(x-1) by ring, hat_even, hat_even]
  ring

theorem ramp_small {x : ℝ} (h : 0 ≤ x) (g : x ≤ 1) : ramp x = x := by
  unfold ramp
  rw [hat_up (by linarith : -1 ≤ x-1) (by linarith),
      hat_right (by linarith : 1 ≤ x+1)]
  ring

theorem ramp_identity {x : ℝ} (h : |x| ≤ 1) : ramp x = x := by
  obtain ⟨a,b⟩ := abs_le.mp h
  rcases le_total 0 x with c|c
  · exact ramp_small c b
  · have d := ramp_small (by linarith : 0 ≤ -x) (by linarith)
    rw [ramp_odd] at d
    linarith

theorem ramp_large {x : ℝ} (h : 1 ≤ x) (g : x ≤ 2) : ramp x = 2-x := by
  unfold ramp
  rw [hat_down (by linarith : 0 ≤ x-1) (by linarith),
      hat_right (by linarith : 1 ≤ x+1)]
  ring

theorem ramp_stop {x : ℝ} (h : 2 ≤ x) : ramp x = 0 := by
  unfold ramp
  rw [hat_right (by linarith : 1 ≤ x-1), hat_right (by linarith : 1 ≤ x+1)]
  ring

theorem refine_pos {x : ℝ} (h : 0 ≤ x) :
    2*ramp (x/2)-ramp x = 2*hat (x-2)+hat (x-3) := by
  rcases le_total x 1 with a|a
  · rw [ramp_small (by linarith : 0 ≤ x/2) (by linarith), ramp_small h a,
        hat_left (by linarith : x-2 ≤ -1), hat_left (by linarith : x-3 ≤ -1)]
    ring
  rcases le_total x 2 with b|b
  · rw [ramp_small (by linarith : 0 ≤ x/2) (by linarith), ramp_large a b,
        hat_up (by linarith : -1 ≤ x-2) (by linarith), hat_left (by linarith : x-3 ≤ -1)]
    ring
  rcases le_total x 3 with c|c
  · rw [ramp_large (by linarith : 1 ≤ x/2) (by linarith), ramp_stop b,
        hat_down (by linarith : 0 ≤ x-2) (by linarith),
        hat_up (by linarith : -1 ≤ x-3) (by linarith)]
    ring
  rcases le_total x 4 with d|d
  · rw [ramp_large (by linarith : 1 ≤ x/2) (by linarith), ramp_stop b,
        hat_right (by linarith : 1 ≤ x-2), hat_down (by linarith : 0 ≤ x-3) (by linarith)]
    ring
  rw [ramp_stop (by linarith : 2 ≤ x/2), ramp_stop b,
      hat_right (by linarith : 1 ≤ x-2), hat_right (by linarith : 1 ≤ x-3)]
  ring

theorem offset_odd (x a : ℝ) : hat (-x-a) = hat (x+a) := by
  rw [show -x-a = -(x+a) by ring, hat_even]

theorem refine (x : ℝ) :
    2*ramp (x/2)-ramp x =
      2*(hat (x-2)-hat (x+2)) + (hat (x-3)-hat (x+3)) := by
  rcases le_total 0 x with h|h
  · rw [refine_pos h, hat_right (by linarith : 1 ≤ x+2), hat_right (by linarith : 1 ≤ x+3)]
    ring
  have f := refine_pos (by linarith : 0 ≤ -x)
  rw [neg_div,ramp_odd,ramp_odd,offset_odd,offset_odd] at f
  rw [hat_left (by linarith : x-2 ≤ -1), hat_left (by linarith : x-3 ≤ -1)]
  linarith

theorem scale_update (d k : ℝ) :
    2*k*ramp (d/(2*k))-k*ramp (d/k) =
      k*(2*(hat (d/k-2)-hat (d/k+2))+(hat (d/k-3)-hat (d/k+3))) := by
  rw [show d/(2*k) = (d/k)/2 by rw [div_div, mul_comm k]]
  rw [← refine]
  ring

theorem terminal_scale {d k : ℝ} (hk : 0 < k) (h : |d| ≤ k) : k*ramp (d/k) = d := by
  have b : |d/k| ≤ 1 := by
    rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
    simpa using h
  rw [ramp_identity b]
  field_simp

theorem telescope (n : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (x (i+1) - x i) = x n - x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    ring

theorem difference_transport {ι : Type*} (s : Finset ι) (a : ι → ι → ℝ) (w : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, (w j-w i)*a i j =
      (∑ j ∈ s, w j*(∑ i ∈ s, a i j)) - ∑ i ∈ s, w i*(∑ j ∈ s, a i j) := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := s) (t := s) (f := fun i j => w j * a i j)]

theorem pair_square (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]

theorem pair_budget {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hx : ∑ i ∈ s, (x i)^2 ≤ 1) (hy : ∑ i ∈ s, (y i)^2 ≤ 1) :
    ∑ i ∈ s, x i*y i ≤ 1 := by
  have g : ∑ i ∈ s, 2*(x i*y i) ≤ ∑ i ∈ s, ((x i)^2+(y i)^2) := by
    apply Finset.sum_le_sum
    intro i _
    linarith [pair_square (x i) (y i)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at g
  linarith

theorem leaf_identity (p q : ℝ) : p*(1-q)-(p-q) = (1-p)*q := by ring

theorem layer_bound (n : ℕ) (a : ℕ → ℝ) {e : ℝ}
    (h : ∀ k, k < n → a (k+1) ≤ a k+e) : a n ≤ a 0+n*e := by
  induction n with
  | zero => simp
  | succ n ih =>
    have b := ih (fun k hk => h k (by omega))
    push_cast
    linarith [h n (by omega)]

theorem single_charge {u p v q : ℝ} (h : u ≤ p+q) (g : p ≤ v-q) : u ≤ v := by linarith

theorem sum_current {n : ℕ} {j : ℕ → ℝ} {b e : ℝ}
    (h : ∀ k, k < n → j k ≤ b+e) : ∑ k ∈ Finset.range n, j k ≤ n*(b+e) := by
  calc
    _ ≤ ∑ _k ∈ Finset.range n, (b+e) := Finset.sum_le_sum fun k hk => h k (Finset.mem_range.mp hk)
    _ = _ := by simp [mul_add]

theorem band_count (b a c d k : ℝ) (h : a-b = k*(2*c+d)) : a = b+2*k*c+k*d := by linarith

theorem rare_charge {k e x y : ℝ} (hk : 0 ≤ k) (hx : x ≤ e) (hy : y ≤ e) :
    k*(x+y) ≤ 2*k*e := by nlinarith [mul_le_mul_of_nonneg_left (add_le_add hx hy) hk]

theorem regular_gain {a b e : ℝ} (h : b+e ≤ a) (g : 0 ≤ e) : b ≤ a := by linarith

theorem drift_lower {r c j t : ℝ} (h : c*r ≤ j*t) (ht : 0 < t) :
    c*r/t ≤ j := by rw [div_le_iff₀ ht]; linarith

end Current38
end
