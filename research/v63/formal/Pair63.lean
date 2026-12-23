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

/- Auxiliary algebra for the information gain and spectral estimates.
   All analytic and many-body estimates remain external. -/
noncomputable section
namespace Joint63

theorem near_far {A : Type*} [Ring A] (l r : A) :
    (r-l) + (l+(1-r)) = 1 := by noncomm_ring

theorem near_outer {A : Type*} [Ring A] (l r L R : A) :
    (r-l)*(L+(1-R)) =
    (1-l)*L-(1-r)*L+r*(1-R)-l*(1-R) := by noncomm_ring

theorem directional_resolution {A : Type*} [Ring A] (r s t x : A) :
    x = (1-t)*x + (1-s)*(t*x) + (1-r)*(s*(t*x)) + r*(s*(t*x)) := by
  noncomm_ring

theorem opposite_crossing {A : Type*} [Ring A] (r p q : A) :
    (r-p)*q = (1-p)*q-(1-r)*q := by noncomm_ring

theorem isometric_terms (u v term : ℝ) :
    (u-term)-(v-term)=u-v := by ring

theorem derivative_isometry (a b c d x y : ℝ)
    (h : a*b=c*d) : (x-a*b)-(y-c*d)=x-y := by rw [h];ring

theorem paired_directions (a b c d : ℝ) :
    |(a+b)-(c+d)| ≤ |a-c|+|b-d| := by
  rw [show (a+b)-(c+d)=a-c+(b-d) by ring]
  exact abs_add_le _ _

theorem ratio_absorb (z base w : ℝ) (hz : z ≤ base+w)
    (hw : w ≤ z/2) : z ≤ 2*base := by linarith

theorem square_charge (x y a b : ℝ)
    (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) (le_trans (abs_nonneg x) hx)

theorem sum_two_grids {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    |(∑ i ∈ s, u i) - ∑ i ∈ s, v i| ≤ ∑ i ∈ s, |u i-v i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem signed_total {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, (a i - b i) = ∑ i ∈ s, a i - ∑ i ∈ s, b i := by
  rw [Finset.sum_sub_distrib]

theorem gain_telescope (a b c d x y z : ℝ) :
    (x+y-z)+(a+b-x)+(c+d-y)=a+b+c+d-z := by ring

theorem true_change (x y a b c d : ℝ)
    (h : x=a+c+d) (k : y=b+c+d) : x-y=a-b := by linarith

theorem shift_error (a b c d u v : ℝ)
    (h : |a-b| ≤ u) (k : |c-d| ≤ v) : b-d ≥ a-c-u-v := by
  have h₁ := (abs_le.mp h).2
  have h₂ := (abs_le.mp k).1
  linarith

theorem conditional_inversion (p r m u : ℝ)
    (h : p*r*m ≤ p+u) (k : 2*p ≤ p*r*m) : p*r*m/2 ≤ u := by
  linarith

theorem retain_coarse (total fine heat : ℝ) (h : 3*heat ≤ total)
    (k : fine ≤ heat) : 2*heat ≤ total-fine := by linarith

theorem remove_buffers (a b c d m : ℝ)
    (h : 5*m ≤ a) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) :
    2*m ≤ a-b-c-d := by linarith

theorem count_gains {ι : Type*} (s : Finset ι) (x : ι → ℝ) (m c : ℝ)
    (h : m ≤ ∑ i ∈ s, x i) (b : ∀ i ∈ s, x i ≤ c) :
    m ≤ (s.card : ℝ)*c := by
  calc
    m ≤ ∑ i ∈ s, x i := h
    _ ≤ ∑ _i ∈ s, c := Finset.sum_le_sum b
    _ = (s.card : ℝ)*c := by simp

theorem equilibrium_ratio (a r : ℝ) (h : (1+a)*r=a-1) :
    (1+a)*(1-r)=2 ∧ (1+a)*(1+r)=2*a := by
  constructor <;> linarith

theorem thermal_balance (a r x y : ℝ) (h : (1+a)*r=a-1) :
    (1+a)/2*((1-r)*x-(1+r)*y) = x-a*y := by
  have e := equilibrium_ratio a r h
  calc
    _ = ((1+a)*(1-r))*x/2 - ((1+a)*(1+r))*y/2 := by ring
    _ = _ := by rw [e.1,e.2];ring

theorem thermal_error (a r v x y : ℝ) (h : (1+a)*r=a-1) :
    (1+a)/2*((1-v)*x-(1+v)*y)-(x-a*y) = (1+a)/2*(r-v)*(x+y) := by
  rw [← thermal_balance a r x y h];ring

theorem reflected_cost (a : ℝ) : (1+a)^2 ≤ 2*(1+a^2) := by
  nlinarith [sq_nonneg (1-a)]

theorem error_square (a b : ℝ) : (a+b)^2 ≤ 2*a^2+2*b^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem joint_cost (a b q c d : ℝ)
    (h : a ≤ q*b+c) (k : b ≤ d) (hq : 0 ≤ q) : a ≤ q*d+c := by
  linarith [mul_le_mul_of_nonneg_left k hq]

theorem grouped_min (x a b e : ℝ) (h : x ≤ a+e) (k : x ≤ b+e) :
    x ≤ min a b + e := by
  have p : x-e ≤ min a b := le_min (by linarith) (by linarith)
  linarith

theorem three_spin_square {A : Type*} [Ring A] (u p : A) (hu : u*u=1) :
    (u-p)*(u-p)=1+p*p-(u*p+p*u) := by
  calc
    _ = u*u+p*p-(u*p+p*u) := by noncomm_ring
    _ = _ := by rw [hu]

theorem positive_perturbation (a b : ℝ) (k : |b-a| < a) :
    0 < b := by linarith [(abs_lt.mp k).1]

theorem negative_perturbation (a b : ℝ) (k : |b-a| < -a) :
    b < 0 := by linarith [(abs_lt.mp k).2]

theorem perturb_budget (h b : ℝ) (hh : h ≤ 1/10000000) (hb : b ≤ 1/10000000) :
    240*(12*b+5*h)+36*b < 1/1000 := by linarith

theorem first_margin (q a : ℝ) (hq : (12/100:ℝ)^2 ≤ q*(103/100)^2)
    (ha : a ≤ 72/10000) : q-a > 6/1000 := by linarith

theorem first_sign (u v : ℝ) (hu : u > 6/1000) (hv : |v-u| < 1/1000) :
    v > 0 := by linarith [(abs_lt.mp hv).1]

theorem second_sign (u v : ℝ) (hu : u < -(3/1000)) (hv : |v-u| < 1/1000) :
    v < 0 := by linarith [(abs_lt.mp hv).2]

end Joint63
#print axioms Joint63.near_far
#print axioms Joint63.near_outer
#print axioms Joint63.directional_resolution
#print axioms Joint63.opposite_crossing
#print axioms Joint63.isometric_terms
#print axioms Joint63.derivative_isometry
#print axioms Joint63.paired_directions
#print axioms Joint63.ratio_absorb
#print axioms Joint63.square_charge
#print axioms Joint63.sum_two_grids
#print axioms Joint63.signed_total
#print axioms Joint63.gain_telescope
#print axioms Joint63.true_change
#print axioms Joint63.shift_error
#print axioms Joint63.conditional_inversion
#print axioms Joint63.retain_coarse
#print axioms Joint63.remove_buffers
#print axioms Joint63.count_gains
#print axioms Joint63.equilibrium_ratio
#print axioms Joint63.thermal_balance
#print axioms Joint63.thermal_error
#print axioms Joint63.reflected_cost
#print axioms Joint63.error_square
#print axioms Joint63.joint_cost
#print axioms Joint63.grouped_min
#print axioms Joint63.three_spin_square
#print axioms Joint63.positive_perturbation
#print axioms Joint63.negative_perturbation
#print axioms Joint63.perturb_budget
#print axioms Joint63.first_margin
#print axioms Joint63.first_sign
#print axioms Joint63.second_sign
