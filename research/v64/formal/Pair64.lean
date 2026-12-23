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

/- Auxiliary identities and strict margins used in the thermal propagation paper.
   Neither relative entropy nor the analytic estimates are formalized here. -/
noncomputable section
namespace Joint64

theorem orthogonal_split {A : Type*} [Ring A] (p q : A) :
    p+(1-q)+q*(1-p)-(1-q)*p=1 := by noncomm_ring

theorem first_turn {A : Type*} [Ring A] (l i r : A) :
    i*(r-l)-(i-l) = -i*(1-r)+(1-i)*l := by noncomm_ring

theorem other_turn {A : Type*} [Ring A] (l i r : A) :
    (1-i)*(r-l)-(r-i) = i*(1-r)-(1-i)*l := by noncomm_ring

theorem next_error {A : Type*} [Ring A] (T l i r : A) :
    i*T-(i-l)=i*(T-(r-l))+(-i*(1-r)+(1-i)*l) := by noncomm_ring

theorem weighted_comparison {A : Type*} [Ring A] (a b c d q : A) :
    a*q*b-c*q*d = (a-c)*q*b+c*q*(b-d) := by noncomm_ring

theorem order_double (n f : ℝ) :
    (1+n)*f+(n+f)*n+f*(1+2*n)=2*f+4*n*f+n^2 := by ring

theorem generator_gain (o i g r : ℝ) :
    o+(g-i)+r=g+(o-i)+r := by ring

theorem splice_exact (a b c : ℝ) :
    c+(b-c)+(a-b)=a := by ring

theorem projected_current (u v i j : ℝ) :
    (u-i)-(v-i)+(v-j)=u-j := by ring

theorem inner_slack (v : ℝ) :
    1+(1+v)-5*(1+3*v/4)/2+(1+v)/2= -3*v/8 := by ring

theorem raw_edge_slack (v : ℝ) :
    1+v-((1+v)/2+(1+3*v/4)/2)=v/8 := by ring

theorem rough_slack (v : ℝ) :
    1+v-2*(1+3*v/4) = -1-v/2 := by ring

theorem filter_room (v u x : ℝ) :
    2*((1+v)-(1-u-x))-2*(v+u-x)=4*x := by ring

theorem retained_speed (v u x : ℝ) :
    1-u+2*(v+u-x)/2=1+v-x := by ring

theorem location_slack (v u x : ℝ) :
    (1-v)*((1+v)-(1-u-x))-v*((1-u-x)-2*(v+u-x)) =
      v^2+(1+2*v)*u+(1-2*v)*x := by ring

theorem delay_slack (v u : ℝ) :
    (1-u-v^2/100) - (1+(v*(1-v-2*u)+v^2/100)-(v+u-v^2/100))
    = 97*v^2/100+2*v*u := by ring

theorem delay_strict (v u : ℝ) (hv : 0<v) (hu : 0≤u) :
    1+(v*(1-v-2*u)+v^2/100)-(v+u-v^2/100)<1-u-v^2/100 := by
  have h : 0 < 97*v^2/100+2*v*u := by positivity
  linarith [delay_slack v u]

theorem matched_cap (v u x : ℝ) (hv : v ≤ 1/2) (hu : u ≤ (1-v)/2) :
    (v*(1-v-2*u)+x)+(v+u-x) ≤ (1+v)/2 := by
  have h := mul_nonneg (show 0 ≤ 1-2*v by linarith) (sub_nonneg.mpr hu)
  linarith

theorem weighted_split (v u x : ℝ) :
    (1-u)-(1-v)*(1+v-2*(v+u-x))-(v+u-x)=
       v*(1-v-2*u)+(2*v-1)*x := by ring

theorem h_strict (v u : ℝ) (hv : 0<v) (hu : 0≤u) :
    v*(1-v-2*u)+v^2/100 < v := by
  nlinarith [mul_nonneg hv.le hu, sq_pos_of_pos hv]

theorem subcritical_first (u q : ℝ) :
    (1+u)-2*q*(1-u)=1+u-2*q+2*q*u := by ring

theorem subcritical_second (u q : ℝ) :
    (2+u)-(1+5*q/2)*(1-u)=1+2*u-5*q*(1-u)/2 := by ring

theorem switched_radius (u a q : ℝ) :
    -u*(a+q)+a/2=(1/2-u)*a-u*q := by ring

theorem switch_boundary (u q : ℝ) (hu : 0 < u) :
    ((1/2-u)*q/u < (1+u)+u*q) ↔ ((1/2-u-u^2)*q < u*(1+u)) := by
  rw [div_lt_iff₀ hu]
  constructor <;> intro h <;> linarith

theorem selected_residual (c e r : ℝ) :
    e ≤ c*r+max (e-c*r) 0 := by linarith [le_max_left (e-c*r) (0:ℝ)]

theorem tail_pieces (x y : ℝ) : (x+y)^2 ≤ 2*x^2+2*y^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem selected_parent (m p h f M : ℝ) (hp : 0≤p) (hm : M ≤ p*m)
    (hf : m ≤ h+f) (ha : p*f ≤ M/2) : M/2 ≤ p*h := by
  linarith [mul_le_mul_of_nonneg_left hf hp]

theorem gain_telescope (a b c d : ℝ) :
    (a-b)-(c-d)=(a-c)-(b-d) := by ring

theorem signed_endpoints (a b c d A B : ℝ) (ht : |a-b| ≤ A)
    (he : |c-d| ≤ B) : |(a-c)-(b-d)| ≤ A+B := by
  rw [gain_telescope a c b d]
  rw [abs_le] at ht he ⊢
  constructor <;> linarith

theorem next_direction (a : ℝ) :
    1+4*a/5-(1-7*(4*a/5)/16)*(1+a)=3*a/20+7*a^2/20 := by ring

theorem direction_power (v r : ℝ) :
    2*((1+v)-(1-r-7*v/16))-(v+2*r)=15*v/8 := by ring

theorem direction_junction (v r : ℝ) :
    (1-r-7*v/16)-(1+v/64-(v+2*r)/2)=3*v/64 := by ring

theorem comparison_exponent (v r t : ℝ) :
    (1-r)-t*((1+v)-(v+2*r))-(v+2*r)/2=
       -v/2+(1-t)*(1-2*r) := by ring

end Joint64
end

#print axioms Joint64.orthogonal_split
#print axioms Joint64.first_turn
#print axioms Joint64.other_turn
#print axioms Joint64.next_error
#print axioms Joint64.weighted_comparison
#print axioms Joint64.order_double
#print axioms Joint64.generator_gain
#print axioms Joint64.splice_exact
#print axioms Joint64.projected_current
#print axioms Joint64.inner_slack
#print axioms Joint64.raw_edge_slack
#print axioms Joint64.rough_slack
#print axioms Joint64.filter_room
#print axioms Joint64.retained_speed
#print axioms Joint64.location_slack
#print axioms Joint64.delay_slack
#print axioms Joint64.delay_strict
#print axioms Joint64.matched_cap
#print axioms Joint64.weighted_split
#print axioms Joint64.h_strict
#print axioms Joint64.subcritical_first
#print axioms Joint64.subcritical_second
#print axioms Joint64.switched_radius
#print axioms Joint64.switch_boundary
#print axioms Joint64.selected_residual
#print axioms Joint64.tail_pieces
#print axioms Joint64.selected_parent
#print axioms Joint64.gain_telescope
#print axioms Joint64.signed_endpoints
#print axioms Joint64.next_direction
#print axioms Joint64.direction_power
#print axioms Joint64.direction_junction
#print axioms Joint64.comparison_exponent
