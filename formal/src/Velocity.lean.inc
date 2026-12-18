open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

def paceDen15 (u x : ℝ) := 2*(u + x/(1-u))
def paceLim15 (u : ℝ) := (1/2-u)*(1-u)
def paceNext15 (u x : ℝ) := x / paceDen15 u x
def speedPow15 (u : ℝ) := u/(1-u)

theorem critical_speed15 (u : ℝ) (h : u < 1) :
    (1+u)+u*speedPow15 u = 1/(1-u) := by
  have hn : 1-u ≠ 0 := by linarith
  unfold speedPow15
  field_simp
  ring

theorem critical_balance15 (u : ℝ) (h : u < 1) :
    (1+speedPow15 u)*u = speedPow15 u := by
  have hn : 1-u ≠ 0 := by linarith
  unfold speedPow15
  field_simp
  ring

theorem critical_den15 {u x : ℝ} (hu : u < 1) (hx : paceLim15 u < x) :
    1 < paceDen15 u x := by
  unfold paceLim15 at hx
  have h := (lt_div_iff₀ (by linarith : 0 < 1-u)).mpr hx
  unfold paceDen15
  linarith

theorem critical_duration15 {u x : ℝ} (hu : u < 1) (hx : paceLim15 u < x) :
    (1+u)*((1+speedPow15 u*x)/paceDen15 u x + paceNext15 u x) =
      (1+speedPow15 u*x)/paceDen15 u x + 1/2 := by
  have hn : 1-u ≠ 0 := by linarith
  have hd : paceDen15 u x ≠ 0 := by linarith [critical_den15 hu hx]
  unfold paceNext15
  field_simp
  unfold speedPow15 paceDen15
  field_simp
  ring

theorem critical_diff15 {u x : ℝ} (hu : u < 1) (hx : paceLim15 u < x) :
    paceNext15 u x - paceLim15 u =
      2*u*(x-paceLim15 u)/paceDen15 u x := by
  have hn : 1-u ≠ 0 := by linarith
  have hd : paceDen15 u x ≠ 0 := by linarith [critical_den15 hu hx]
  unfold paceNext15
  field_simp
  unfold paceLim15 paceDen15
  field_simp
  ring

theorem critical_shrink15 {u x : ℝ} (hp : 0 < u) (hu : u < 1) (hx : paceLim15 u < x) :
    0 < paceNext15 u x - paceLim15 u ∧
    paceNext15 u x - paceLim15 u ≤ 2*u*(x-paceLim15 u) := by
  rw [critical_diff15 hu hx]
  have ha : 0 < 2*u*(x-paceLim15 u) :=
    mul_pos (mul_pos (by norm_num) hp) (sub_pos.mpr hx)
  have hd := critical_den15 hu hx
  exact ⟨div_pos ha (by linarith), div_le_self ha.le hd.le⟩

theorem critical_gain15 (u : ℝ) (hp : 0 < u) (hu : u < 1/2) :
    0 < paceLim15 u ∧ paceLim15 u < scaleLimit14 (1+u) := by
  have h : 0 < (1+u)+((1+u)-1)^2 := by positivity
  unfold paceLim15 scaleLimit14
  refine ⟨mul_pos (by linarith) (by linarith), (lt_div_iff₀ h).mpr ?_⟩
  have e : 0 < (1/2-u)*u^3 := mul_pos (by linarith) (by positivity)
  linarith

theorem critical_samples15 (u : ℝ) :
    1/2-u - paceLim15 u = u*(1/2-u) := by
  unfold paceLim15
  ring

theorem critical_examples15 :
    speedPow15 (1/4) = 1/3 ∧ paceLim15 (1/4) = 3/16 ∧
      paceLim15 (1/3) = 1/9 ∧ speedPow15 (1/3) = 1/2 := by
  norm_num [speedPow15, paceLim15]

theorem moving_frame15 (x v T R l θ : ℝ) :
    (x+v*T+2*R+l) - (x+v*(T/2)+R+θ*l) - (v*(T/2)+R) = (1-θ)*l ∧
    (x+v*T+2*R+l) - (v*(T/2)+R+θ*l) - (x+v*(T/2)+R+θ*l) = (1-2*θ)*l := by
  constructor <;> ring

theorem static_budget15 (T : ℝ) (h : 0 < T) :
    (2-1/T) - (2-1/(T/2)) = 1/T := by
  field_simp
  ring

theorem far_root15 (a b : ℝ) (hb : 0 ≤ b)
    (h : a^8 ≤ 51/100*b^8) : a ≤ 94/100*b := by
  by_contra! hh
  have e := pow_lt_pow_left₀ hh (by positivity) (by norm_num : (8:ℕ) ≠ 0)
  have h8 : 0 ≤ b^8 := by positivity
  linarith

theorem far_slack15 (θ : ℝ) (h : 0 ≤ θ) (hs : θ ≤ 1/16384) :
    (1+4*θ)*(1+256*(94/100*θ)) ≤ 1+246*θ := by
  nlinarith [mul_le_mul_of_nonneg_right hs h]

theorem near_slack15 (θ : ℝ) (h : 0 ≤ θ) (hs : θ ≤ 1) :
    (θ^6)^2 ≤ θ^8*θ := by
  rw [← pow_mul, ← pow_succ]
  exact pow_le_pow_of_le_one h hs (by decide)

theorem combine_slack15 {θ z e f n b : ℝ} (hz : 0 ≤ z) (h : 0 ≤ θ)
    (ha : 1 ≤ b) (hf : 2*f ≤ z*(1+246*θ))
    (hn' : n^2 ≤ z*θ) (he : 0 ≤ e) :
    b*(2*f+n^2) + e*z ≤ (b+e)*(z*(1+256*θ)) := by
  have k : 2*f+n^2 ≤ z*(1+256*θ) := by nlinarith
  have m := mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ b)
  have l : 0 ≤ e*z*θ := by positivity
  linarith

theorem reset_budget15 {e s m a z : ℝ} (hz : e ≤ z) (he : 0 < e)
    (hs : s ≤ e/10) (hm : m ≤ e/10) (ha : a ≤ e/10) :
    s + 4*m + a ≤ z := by linarith

theorem velocity_budget15 (u : ℝ) (hu : u < 1) :
    (1+u)*(1/2-u)*(1-u) =
      (1/2-u) - speedPow15 u*u*((1/2-u)*(1-u)) := by
  have hn : 1-u ≠ 0 := by linarith
  unfold speedPow15
  field_simp
  ring

theorem endpoint_velocity15 :
    (3/4:ℝ) * (1+speedPow15 (1/2)/(2*(1+1/2))) = 1 := by
  norm_num [speedPow15]

theorem mixed_exponent15 (u : ℝ) :
    (1-2*u)/3 - 2*u = (1-8*u)/3 := by ring

end SpinCut
end
