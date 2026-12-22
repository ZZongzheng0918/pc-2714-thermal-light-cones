import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- Auxiliary scalar results for note 57. No physical theorem is asserted here. -/
noncomputable section
namespace Joint57

theorem first_margin (u : ℝ) :
    (1+u)*((1/2-u)*(1-u)) - (1/2-u-u^2) = u^2*(1/2+u) := by ring

theorem first_margin_pos (u : ℝ) (hu : 0 < u) :
    1/2-u-u^2 < (1+u)*((1/2-u)*(1-u)) := by
  apply sub_pos.mp
  rw [first_margin]
  positivity

theorem growth_gap (u : ℝ) (k : u < 1/2) :
    u < (1+u)/2 ∧ u < (2+4*u)/5 := by constructor <;> linarith

theorem old_rate (u : ℝ) (h : u < 1/2) :
    (1+u+u*(u/(1-u)))*(1-u) = 1 := by
  have g : 1-u ≠ 0 := by linarith
  field_simp
  ring

theorem growth_ceiling (u q : ℝ) (hu : 0 < u)
    (hq : 5*(1-u)*q < 2+4*u) :
    (1-u)*q < 1/2+u := by nlinarith

theorem far_saving (u q : ℝ) (h : (1-u)*q < 1/2+u) :
    3*q/2 < (1/2+u)*(1+q) := by nlinarith

theorem local_power (u q : ℝ) :
    (2+u)-(1-u)*(1+5*q/2) = (2+4*u-5*(1-u)*q)/2 := by ring

theorem mesh_start (u : ℝ) (h : 0 < u) :
    1/2-u < (1+u)*(1-u)+u^2 := by nlinarith

theorem mesh_margin (u q step : ℝ) :
    (1+u)+u*(q-step)-(1/2-u)*(q/u+2*step) =
    (1+u+u*q-(1/2-u)*(q/u))-(1-u)*step := by ring

theorem strip_overlap (u step : ℝ) (hu : 0 < u) (ku : u < 1/2)
    (he : 0 < step) : 2*step < step/u := by
  apply (lt_div_iff₀ hu).2
  nlinarith

theorem allowance_margin (u q : ℝ) (hu : 0 < u) (hq : u < q*(1-u)) :
    q < q/u-1 := by
  suffices q+1 < q/u by linarith
  apply (lt_div_iff₀ hu).2
  nlinarith

theorem strict_switch (u q b t : ℝ) (hu : 0 < u)
    (eq : t*(1+u+u*q) = b) (h : b*q < u*(1+u+u*q))
    (hp : 0 < 1+u+u*q) : b-u^2 < t*(1+u) := by
  have v : t*q < u := by
    apply lt_of_mul_lt_mul_right _ hp.le
    calc
      t*q*(1+u+u*q) = b*q := by rw [← eq]; ring
      _ < _ := h
  nlinarith [mul_lt_mul_of_pos_left v hu]

theorem radius_balance (u q b t : ℝ)
    (h : t*(1+u+u*q) = b) : b-u*q*t = (1+u)*t := by nlinarith

theorem disk_deficit (D t x : ℝ) (hx : 0 < x)
    (h : x^2 ≤ 2*D*t*x) : x ≤ 2*D*t := by
  apply le_of_mul_le_mul_right _ hx
  nlinarith

theorem square_completion (d z c : ℝ) (hc : 0 < c) :
    z*d-c*d^2 ≤ z^2/(4*c) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*c)).2
  nlinarith [sq_nonneg (z-2*c*d)]

theorem strip_monotone (k a x y : ℝ) (h : x ≤ y) (g : a ≤ 1) :
    x+a*(1+k-x) ≤ y+a*(1+k-y) := by nlinarith

theorem first_jump : (1-7*(0.32:ℝ)/16)*(1+0.52) < 1+0.32 := by norm_num

theorem induction_margin (a : ℝ) :
    1+4*a/5 - (1-7*(4*a/5)/16)*(1+a) = 3*a/20+7*a^2/20 := by ring

theorem induction_jump (a : ℝ) (ha : 0 < a) :
    (1-7*(4*a/5)/16)*(1+a) < 1+4*a/5 := by
  apply sub_pos.mp
  rw [induction_margin]
  positivity

theorem delay_advance (v a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (h : (1-7*v/16)*(1+a) < 1+v) :
    (1-r-7*v/16)*(1+a) < 1+v := by nlinarith

theorem insertion_gap (v r : ℝ) :
    2*((1+v)-(1-r-7*v/16))-(v+2*r) = 15*v/8 := by ring

theorem localization_delay (v r : ℝ) (hv : 0 < v) :
    (1-r)+(v+2*r)/2 < 1+v := by linarith

theorem localization_instant (v : ℝ) (hv : 0 < v) :
    (1+v)/2+(1+v/4)/2 < 1+v := by linarith

theorem gain_split (v r t : ℝ) :
    (1-r)-t*(1+v-(v+2*r))-(v+2*r)/2 = -v/2+(1-t)*(1-2*r) := by ring

theorem gain_negative (v r t : ℝ) (hv : 0 < v) (hr : 0 ≤ r)
    (ht : 1-t < v/16) (kt : t ≤ 1) :
    (1-r)-t*(1+v-(v+2*r))-(v+2*r)/2 < 0 := by
  rw [gain_split]
  nlinarith

theorem gain_instant (v t : ℝ) :
    (1+v)/2-t*(1+v-(1+v/4))-(1+v/4)/2 =
    -3*v/8+(1-t)*3*v/4 := by ring

theorem match_delay (v r : ℝ) (h : 0 < v) :
    1+v/64-(v+2*r)/2 < 1-r-7*v/16 := by linarith

theorem match_next (v r g : ℝ) (h : 0 < v) (hg : g ≤ v/4) :
    1+v/64-(v+2*r)/2 < 1-(r+g) := by linarith

theorem match_instant (v : ℝ) (h : 0 < v) :
    1+v/64-(1+v/4)/2 < (1+v)/2 := by linarith

theorem freezing (v : ℝ) :
    1+v-2*(1+3*v/4) = -1-v/2 := by ring

theorem differential (v : ℝ) :
    1+(1+v)-5*(1+3*v/4)/2+(1+v)/2 = -3*v/8 := by ring

theorem entropy_current (v : ℝ) (h : 0 < v) :
    2 < (1+v)+(1+v/4) := by linarith

theorem filter_cost (v : ℝ) (hv : 0 < v) :
    (1+v)/2 - 2*(1+v/4) < -1 ∧
    -(3/2)*(1+v/4) < -1 ∧
    (1+v)/4 - 2*(1+v/4) < -1 ∧
    2*(v/100)-2*(1+v/4) < -1 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem residual (A B C D e : ℝ) (he : 0 ≤ e) (h : C ≤ B+e*D)
    (g : A ≤ B+e*C) : A ≤ (1+e)*B+e^2*D := by
  nlinarith [mul_le_mul_of_nonneg_left h he]

theorem lag_room (e : ℝ) (he : 0 < e) :
    (1-e)*(1+e/2) < 1 := by nlinarith

theorem sample_quarter :
    (5/29:ℝ) < 7/40 ∧ (7/40:ℝ) < 3/16 ∧
    (7/40:ℝ)*(1+1/4+(1/4)*(5/7)) = 1/4 := by norm_num

theorem sample_third :
    (1/10:ℝ) < 21/200 ∧ (21/200:ℝ) < 1/9 ∧
    (21/200:ℝ)*(1+1/3+(1/3)*(16/21)) = 1/6 := by norm_num

end Joint57
end

#print axioms Joint57.first_margin
#print axioms Joint57.first_margin_pos
#print axioms Joint57.growth_gap
#print axioms Joint57.old_rate
#print axioms Joint57.growth_ceiling
#print axioms Joint57.far_saving
#print axioms Joint57.local_power
#print axioms Joint57.mesh_start
#print axioms Joint57.mesh_margin
#print axioms Joint57.strip_overlap
#print axioms Joint57.allowance_margin
#print axioms Joint57.strict_switch
#print axioms Joint57.radius_balance
#print axioms Joint57.disk_deficit
#print axioms Joint57.square_completion
#print axioms Joint57.strip_monotone
#print axioms Joint57.first_jump
#print axioms Joint57.induction_margin
#print axioms Joint57.induction_jump
#print axioms Joint57.delay_advance
#print axioms Joint57.insertion_gap
#print axioms Joint57.localization_delay
#print axioms Joint57.localization_instant
#print axioms Joint57.gain_split
#print axioms Joint57.gain_negative
#print axioms Joint57.gain_instant
#print axioms Joint57.match_delay
#print axioms Joint57.match_next
#print axioms Joint57.match_instant
#print axioms Joint57.freezing
#print axioms Joint57.differential
#print axioms Joint57.entropy_current
#print axioms Joint57.filter_cost
#print axioms Joint57.residual
#print axioms Joint57.lag_room
#print axioms Joint57.sample_quarter
#print axioms Joint57.sample_third
