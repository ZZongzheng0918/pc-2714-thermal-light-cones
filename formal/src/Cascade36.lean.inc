noncomputable section
namespace Cascade36

-- Bounds for composition followed by the final-cut estimate.
theorem two_halves {e m c x y : ℝ}
    (hx : x ≤ e*m) (hy : y ≤ e*(c*m)) :
    x+y ≤ (1+c)*e*m := by linarith

theorem reclose {K C d : ℝ} (hK : K ≤ C/2) (hd : d*C^2 ≤ C/2) :
    K+d*C^2 ≤ C := by linarith

theorem error_iter {A : ℝ} (hA : 0 ≤ A) (f : ℕ → ℝ)
    (h : ∀ i, f (i+1) ≤ A*f i) (n : ℕ) :
    f n ≤ A^n*f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (h n).trans (mul_le_mul_of_nonneg_left ih hA)

theorem squeeze {E X Y : ℝ} (h : E ≤ X+E/2) (hy : Y ≤ E) : Y ≤ 2*X := by
  linarith

theorem contraction {a c x : ℝ} (ha : a ≤ 1/2) (hx : 0 ≤ x)
    (h : x ≤ c+a*x) : x ≤ 2*c := by
  nlinarith

theorem exponent_gap {p d : ℝ} (h : 4*(p+d) ≤ 1) :
    1/2-(p+d) > 0 := by linarith

theorem residual_cost {h s e : ℝ} (hs : h ≤ s/4) (he : e ≤ -s/2) :
    h+e ≤ -s/4 := by linarith

theorem level_scale {n : ℕ} :
    (2:ℝ)/((n:ℝ)+8) = (2/((n:ℝ)+6))/(1+2/((n:ℝ)+6)) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  field_simp
  ring

theorem level_gap (n : ℕ) :
    (2:ℝ)/((n:ℝ)+8) < 2/((n:ℝ)+7) ∧
    (2:ℝ)/((n:ℝ)+7) < 2/((n:ℝ)+6) := by
  constructor <;> apply div_lt_div_of_pos_left <;> norm_num <;> positivity

theorem level_cap (n : ℕ) :
    (0:ℝ) < 2/((n:ℝ)+8) ∧ (2:ℝ)/((n:ℝ)+8) ≤ 1/4 := by
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity : (0:ℝ)< n+8)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem mesh_end (n : ℕ) :
    let v := (2:ℝ)/((n:ℝ)+8)
    ((n:ℝ)+6)*v/4 = (1-v)/2 := by
  dsimp
  field_simp
  ring

theorem reciprocal_step (n : ℕ) : (1:ℝ)/(2/((n:ℝ)+6)) = ((n:ℝ)+6)/2 := by
  rw [one_div, inv_div]

theorem final_power (n : ℕ) :
    (2:ℝ)/(3+((n:ℝ)+6)/2) = 4/((n:ℝ)+12) := by
  field_simp
  ring

theorem strict_target {n : ℕ} {k : ℝ} (h : 4 < k*((n:ℝ)+12)) :
    (4:ℝ)/((n:ℝ)+12) < k := (div_lt_iff₀ (by positivity)).mpr h

theorem arbitrary_target {k : ℝ} (hk : 0 < k) :
    ∃ n : ℕ, (4:ℝ)/((n:ℝ)+12) < k := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4/k)
  refine ⟨n, strict_target ?_⟩
  have h := (div_lt_iff₀ hk).mp hn
  nlinarith

-- u measures the loss in the time exponent.
variable {v u : ℝ}

theorem square_slack (hv : 0 < v) (hc : v ≤ 1/4) :
    0 < v^2/100 ∧ v^2/100 ≤ v/400 := by
  constructor
  · positivity
  · nlinarith

theorem width_range (hv : 0 < v) (hc : v ≤ 1/4) (hu : 0 ≤ u)
    (he : u ≤ (1-v)/2) :
    0 < 2*(v+u-v^2/100) ∧ 2*(v+u-v^2/100) < 1+v := by
  have h := square_slack hv hc
  constructor <;> linarith [h.1,h.2]

theorem box_fit (hv : 0 < v) :
    (1-u)+(2*(v+u-v^2/100))/2 < 1+v := by nlinarith

theorem delay_fit (hv : 0 < v) :
    2*(v+u-v^2/100) < 2*((1+v)-(1-u-v^2/100)) := by nlinarith

theorem window_expansion :
    (1-u)-(1-v)*((1+v)-2*(v+u-v^2/100))-(v+u-v^2/100)
    = v*(1-v-2*u)+(2*v-1)*v^2/100 := by ring

theorem upper_window (hv : 0 < v) (hc : v ≤ 1/4) :
    (1-u)-(1-v)*((1+v)-2*(v+u-v^2/100))-(v+u-v^2/100)
       < v*(1-v-2*u)+v^2/100 := by
  rw [window_expansion]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 2*v-1 ≤ 0 by linarith) (sq_nonneg v)]

theorem positive_window (hv : 0 < v) (he : u ≤ (1-v)/2) :
    0 < v*(1-v-2*u)+v^2/100 := by
  nlinarith [mul_nonneg hv.le (show 0 ≤ 1-v-2*u by linarith)]

theorem far_room (hv : 0 < v) (hu : 0 ≤ u) :
    v*(1-v-2*u)+v^2/100 < v := by nlinarith

theorem delay_match (hv : 0 < v) (hu : 0 ≤ u) :
    1+(v*(1-v-2*u)+v^2/100)-(v+u-v^2/100) < 1-u-v^2/100 := by
  nlinarith

theorem junction_match (hv : 0 < v) (hc : v ≤ 1/4) (hu : 0 ≤ u) :
    1+max 0 (v*(1-v-2*u)-v/4)+v^2/100-(v+u-v^2/100) < 1-u-v/4 := by
  rcases le_total 0 (v*(1-v-2*u)-v/4) with h|h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

theorem short_matching {w : ℝ} (hv : 0 < v) (hu : 0 ≤ u) (hw : u ≤ w) :
    1+(v*(1-v-2*w)+v^2/100)-(v+w-v^2/100) < 1-w := by
  have h := delay_match hv (hu.trans hw)
  nlinarith

theorem upper_sum (hc : v ≤ 1/4) (he : u ≤ (1-v)/2) :
    (v*(1-v-2*u)+v^2/100)+(v+u-v^2/100) ≤ (1+v)/2 := by
  nlinarith [mul_nonneg (show 0 ≤ 1-2*v by linarith)
    (show 0 ≤ 1-v-2*u by linarith)]

theorem interior_room (hv : 0 < v) :
    1+(1+v)-5*(1+3*v/4)/2+(1+v)/2 < 0 := by linarith

theorem grid_room (hv : 0 < v) : (1+v)-2*(1+3*v/4) < -1 := by linarith

theorem end_room (hv : 0 < v) :
    (1+v)/2+(1+v/4)/2 < 1+v := by linarith

theorem end_window (hv : 0 < v) (hc : v ≤ 1/4) :
    (1+v)/2-(1-v)*((1+v)-(1+v/4))-(1+v/4)/2 < 0 := by
  nlinarith

theorem end_matching (hv : 0 < v) (hc : v ≤ 1/4) :
    1+v^2/100-(1+v/4)/2 < (1+v)/2 := by nlinarith

theorem layer_transport (hv : 0 < v) (hc : v ≤ 1/4) (hu : 0 ≤ u) :
    (1-v)*(1-u-v^2/100)+v*((1-u-v^2/100)-2*(v+u-v^2/100)) <
      (1-v)*(1+v) := by
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 2*v-1 ≤ 0 by linarith)
    (sq_nonneg v)]

theorem top_strip (hv : 0 < v) (hc : v ≤ 1/4) (hu : 0 ≤ u) :
    1+v+(1-u-v^2/100)-2-2*(v+u-v^2/100) < 0 := by nlinarith

theorem phase_room (hv : 0 < v) :
    -(1+v)+3*(v/100)/2 < -1 := by linarith

theorem retain_signal {x y e : ℝ} (h : x ≤ y+e) (hy : 0 ≤ y) (he : 0 ≤ e)
    (hsmall : 2*e ≤ x) : x^2 ≤ 4*y^2 := by
  have h1 : x ≤ 2*y := by linarith
  nlinarith

end Cascade36
end
