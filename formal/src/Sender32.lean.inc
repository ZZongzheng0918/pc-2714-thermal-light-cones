noncomputable section
namespace Sender32

-- Two successive tests are a column isometry even for incompatible projections.
theorem sequential_split {R : Type*} [Ring R] (P S : R) :
    P+S*(1-P)+(1-S)*(1-P) = 1 := by noncomm_ring

theorem restore_tail {R : Type*} [Ring R] (P S : R) :
    (1-S)*(1-P) = (1-S)-(1-S)*P := by noncomm_ring

theorem sequential_mass {a b c d n : ℝ}
    (h : a^2 + b^2 = n^2) (k : c^2+d^2=b^2) :
    a^2+c^2+d^2=n^2 := by linarith

theorem coherent_cross {a b d e c : ℝ} (h : c^2 ≤ a*b) (k : (-c)^2 ≤ d*e) :
    c^2 ≤ min (a*b) (d*e) := by
  exact le_min h (by linarith)

theorem projected_gram {a b c d u v : ℝ} (h : a+c=u) (k : b+d=v) (x : ℝ) :
    (a + 2*x + b) + (c - 2*x + d) = u+v := by linarith

theorem unit_pair {a b c d : ℝ} (h : a^2+b^2=1) (k : c^2+d^2=1) :
    (a*d+b*c)^2+(a*c-b*d)^2=1 := by
  calc
    _ = (a^2+b^2)*(c^2+d^2) := by ring
    _ = _ := by rw [h,k,mul_one]

theorem angular_slack {a b c d : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a^2+b^2=1) (k : c^2+d^2=1) :
    a*d+b*c ≤ a+c := by
  have hh : d ≤ 1 := by nlinarith [sq_nonneg c]
  have hb : b ≤ 1 := by nlinarith [sq_nonneg a]
  linarith [mul_le_mul_of_nonneg_left hh ha, mul_le_mul_of_nonneg_right hb hc]

theorem projection_defect {a b c d : ℝ} (h : a^2+b^2=1) (k : c^2+d^2=1) :
    1-(a*d+b*c)^2=(a*c-b*d)^2 := by linarith [unit_pair h k]

theorem midpoint_distance {x a v t r u : ℝ} (h : a ≤ x) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    v*t/2 ≤ (x+2*v*t/2+r+u)-(a+v*t/2) := by linarith

theorem remote_half {e x k : ℝ} (he : e ≤ 3*k) (hx : x ≤ k/2) :
    e/2+x ≤ 2*k := by linarith

theorem remote_reset {e x k : ℝ} (he : e ≤ 2*k) (hx : x ≤ k) :
    e+x ≤ 3*k := by linarith

theorem old_factor : (1:ℝ)/2 < (85/100)^4 := by norm_num

theorem source_factor : (118/100:ℝ)^4 < 2 := by norm_num

theorem old_long {a u x : ℝ} (hx : 0 ≤ x)
    (ha : a ≤ 85/100) (hu : 31/32 ≤ u) :
    a*x/u ≤ 88/100*x := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right ha hx, mul_le_mul_of_nonneg_right hu hx]

theorem fresh_gain {z k : ℝ} (hz : 0 ≤ z) (hk : 118/100 ≤ k) :
    2-k*z+z/100 ≤ 2-z - 17*z/100 := by
  nlinarith [mul_le_mul_of_nonneg_right hk hz]

theorem merge_long {x y e a b : ℝ} (hx : 0 ≤ x)
    (ha : a ≤ 85/100*x + y/2 + e/2) (hb : b ≤ x/100 + y/2 + e/2) :
    a+b ≤ x+y+e := by linarith

theorem contract_long {x y e a : ℝ} (hy : 0 ≤ y) (he : 0 ≤ e)
    (ha : a ≤ 85/100*x + y/2 + e/2) :
    a ≤ 85/100*(x+y+e) := by linarith

theorem unbalanced {x y e z a b : ℝ} (hy : 0 ≤ y) (he : 0 ≤ e)
    (hz : z=x+y+e) (h1 : a ≤ 88/100*x+y+e/2)
    (h2 : b ≤ 32*y+e/2+x/1000) (h3 : y+e ≤ z/10000) :
    a+b ≤ 9*z/10 := by linarith

theorem small_radius {u : ℝ} (hl : 0 ≤ u) (hu : u ≤ 1/32) :
    (1+4*u)*(1-u)^2 ≥ 1 := by
  have h : 0 ≤ u*(2-7*u+4*u^2) := mul_nonneg hl (by nlinarith [sq_nonneg u])
  linarith

theorem profile_slack {u : ℝ} (hl : 0 ≤ u) (hu : u ≤ 1/1000000) :
    (1+4*u)*(1+4096*(99/100)*u)+20*u ≤ 1+4096*u := by
  nlinarith [mul_le_mul_of_nonneg_left hu hl]

theorem two_long {u z a b : ℝ} (hl : 0 ≤ u) (hu : u ≤ 1/1000000)
    (hz : 0 ≤ z) (hs : a+b ≤ (1+4*u)*z) :
    (a+b)*(1+4096*(99/100)*u)+20*u*z ≤ z*(1+4096*u) := by
  have hp := mul_le_mul_of_nonneg_right (profile_slack hl hu) hz
  have ht := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1+4096*(99/100)*u)
  linarith

theorem short_square {u z n : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1/256)
    (hz : z=u^8) (hn : 0 ≤ n) (hn' : n ≤ 16*u^6) :
    n^2 ≤ z*u := by
  have h1 : n^2 ≤ (16*u^6)^2 := by nlinarith
  have h2 := pow_le_pow_left₀ hu hv 3
  have h3 : 256*u^3 ≤ 1 := by linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hu 9)
  rw [hz]
  linarith

theorem sum_step {x y t e c d : ℝ}
    (hy : 0 ≤ y) (hc : 1 ≤ c)
    (hx : x + 20*y ≤ t) (he : e ≤ (d-c)*t) :
    c*x+y+e ≤ d*t := by nlinarith [mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ c)]

theorem balanced_exponent {q : ℝ} (hq : 0 < q) :
    1-(1+q)/2*(2/(3+q)) = 2/(3+q) := by
  field_simp
  ring

theorem general_power : 2/(3+(1:ℝ)) = 1/2 := by norm_num

theorem saturated_power : 2/(3+(50:ℝ)/17) = 34/101 := by norm_num

theorem better_than_old {q : ℝ} (hq : 0 < q) :
    2/(3+q) < 3/(3+q) := by
  exact div_lt_div_of_pos_right (by norm_num) (by linarith)

end Sender32
end
