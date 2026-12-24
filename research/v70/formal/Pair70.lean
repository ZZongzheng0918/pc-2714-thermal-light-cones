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

import Mathlib.Basic.Complex.Basic

/- Algebra supporting the time and frequency estimates in note 70. -/
noncomputable section
namespace Joint70

theorem projection_budget (full late early : ℝ)
    (h : full=early+late) (he : 0 ≤ early) : late ≤ full := by linarith

theorem double_square (r s : ℝ) : (r+s)^2 ≤ 2*(r^2+s^2) := by
  nlinarith [sq_nonneg (r-s)]

theorem ridge_square (g p x b : ℝ) (k : g*p=b) :
    1-2*b*x+g*x^2=1-b*p+g*(x-p)^2 := by rw [← k]; ring

theorem ridge_min (g p x b : ℝ) (k : g*p=b) (h : 0 ≤ g) :
    1-b*p ≤ 1-2*b*x+g*x^2 := by
  rw [ridge_square g p x b k]
  exact le_add_of_nonneg_right (mul_nonneg h (sq_nonneg _))

theorem shift_overlap (a b : ℝ) : (a-b)^2=a^2+b^2-2*a*b := by ring

theorem resolvent_factor (a u v : ℂ) :
    v-u+Complex.I*a=Complex.I*(a+Complex.I*(u-v)) := by
  rw [mul_add,← mul_assoc,Complex.I_mul_I]
  ring

theorem poisson_even (a w : ℝ) : a^2+(-w)^2=a^2+w^2 := by ring

theorem poisson_ratio (a x y : ℝ) :
    a^2*((2*a)^2+(x+y)^2) ≤ 4*(a^2+y^2)*(a^2+x^2) := by
  have s : 4*(a^2+y^2)*(a^2+x^2)-a^2*((2*a)^2+(x+y)^2)=
      (a*(x-y))^2+2*(a*x)^2+2*(a*y)^2+4*(x*y)^2 := by ring
  linarith [sq_nonneg (a*(x-y)),sq_nonneg (a*x),sq_nonneg (a*y),sq_nonneg (x*y)]

theorem positive_density (a x : ℝ) (h : 0 < a) : 0 < a/(a^2+x^2) := by positivity

theorem shell_separation (u d : ℝ) (hd : 0 < d) :
    u+12*d+3*d < u+12*(2*d)-3*(2*d) := by linarith

theorem scaled_lag (R D a t L : ℝ) (h : D*t=R) (w : L*t*a=1) :
    D=R*L*a := by
  rw [← h]
  calc
    _ = D*(L*t*a) := by rw [w,mul_one]
    _ = _ := by ring

theorem degree_margin (R m k : ℝ) (a : 32*m ≤ R) (b : k ≤ m)
    (c : 0 < m) : 4*m+2*k < R := by linarith

theorem translate_sum (t s r : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h : t+s < r) : t < r ∧ s < r := by constructor <;> linarith

theorem cosine_split (x y : ℝ) : 2*x^2=(x^2+y^2)+(x^2-y^2) := by ring

theorem real_energy (total err u v : ℝ) (h : 2*u=total+v)
    (g : |v| ≤ err) : total-err ≤ 2*u := by linarith [(abs_le.mp g).1]

theorem core_log (k m : ℝ) (h : 10000*k ≤ m) (hm : 0 ≤ m) :
    -m/500-4*m/1000-12*k ≥ -m/100 := by linarith

theorem oscillation_cost (x y a b : ℝ) (h : a ≤ x+y) (g : |x-y| ≤ b) :
    (a-b)/2 ≤ x ∧ (a-b)/2 ≤ y := by
  obtain ⟨p,q⟩ := abs_le.mp g
  constructor <;> linarith

theorem signed_distance (f g w : ℝ) (h : 0 ≤ w*g) (g₀ : |w| ≤ 1) :
    -(w*f) ≤ |f-g| := by
  have k : |w*(f-g)| ≤ |f-g| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right g₀ (abs_nonneg (f-g))
  linarith [neg_le_abs (w*(f-g))]

theorem remove_pole (a x t : ℂ) :
    a+Complex.I*(x-t)=Complex.I*(x-t-Complex.I*a) := by
  rw [mul_sub Complex.I (x-t) (Complex.I*a),← mul_assoc,Complex.I_mul_I]
  ring

theorem truncation_identity {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (1-x)*(∑ j ∈ Finset.range k, x^j) = 1-x^k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem denominator_remainder (x a b : ℂ) (h : b ≠ 0) (g : a ≠ 0) :
    x/a-x/b=x/a*((b-a)/b) := by field_simp

theorem tail_degree (m l k : ℕ) (hm : 8 ≤ m) (hl : 2*l ≤ m)
    (hk : 2*k ≤ m) : l+k+4 ≤ 2*m := by omega

theorem low_band_contradiction (x p e d : ℝ) (h : d ≤ x)
    (u : x ≤ p+e) (v : p+e < d) : False := by linarith

theorem line_mass (p q c : ℝ) (hp : 0 ≤ p) (hq : q ≤ 1)
    (h : c ≤ p*q) : c ≤ p := by nlinarith

theorem count_budget (b c L cost : ℝ) (h : b*c ≤ L*cost) (g : 0 < c) :
    b ≤ L*cost/c := by exact (le_div_iff₀ g).mpr h

theorem maximal_hit (w earlier : ℝ) (h : earlier ≤ w) : earlier+w ≤ 2*w := by linarith

theorem signed_square (x y : ℝ) : (x-y)^2-x^2 = y^2-2*x*y := by ring

theorem shifted_mass (a b x y : ℝ) (h : a=b*(x-y)) :
    a^2-x^2=(b^2-1)*x^2+b^2*(y^2-2*x*y) := by rw [h]; ring

theorem normalized_lower (x y e v d : ℝ) (h : |x-y| ≤ e)
    (g : 4*v*d ≤ y) (k : e ≤ v*d) : 3*v*d ≤ x := by
  linarith [(abs_le.mp h).1]

theorem joint_cost (a b v z : ℝ) (h : v ≤ a+b*z) (g : 2*a ≤ v) :
    v/2 ≤ b*z := by linarith

theorem variance_drop (a b : ℝ) : a^2+b^2-2*a*b=(a-b)^2 := by ring

theorem thermal_deficit (a b x q : ℝ) (h : b=q^2*a) :
    b+q^2*a-2*q*x=2*q*(q*a-x) := by rw [h]; ring

theorem sharp_overlap (u v w : ℝ) (h : 0 ≤ u) (g : v=w-u) :
    v ≤ w := by linarith

theorem positive_match (a b c : ℝ) (h : 0 < a) (g : a*(b-c)^2=0) :
    b=c := by
  have h1 := (mul_eq_zero.mp g).resolve_left (ne_of_gt h)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)

theorem boolean_variance (p : ℝ) : 1-(2*p-1)^2=4*p*(1-p) := by ring

theorem variance_floor (p b : ℝ) (h : b ≤ p) (g : p ≤ 1-b) :
    4*b*(1-b) ≤ 4*p*(1-p) := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-b-p by linarith)]

theorem tag_covariance (p : ℝ) :
    p*(1-(2*p-1))-(1-p)*(-1-(2*p-1))=4*p*(1-p) := by ring

theorem product_derivative {R : Type*} [Ring R] (h a b : R) :
    h*(a*b)-a*b*h=(h*a-a*h)*b+a*(h*b-b*h) := by noncomm_ring

theorem skew_derivative {R : Type*} [Ring R] (h d p : R) (w : h*d=d*h) :
    h*(d*p-p*d)-(d*p-p*d)*h=d*(h*p-p*h)-(h*p-p*h)*d := by
  calc
    _ = (h*d-d*h)*p+d*(h*p-p*h)-(h*p-p*h)*d-p*(h*d-d*h) := by noncomm_ring
    _ = _ := by rw [w]; noncomm_ring

theorem compression {R : Type*} [Ring R] (k p : R) :
    (1-p)*k*(1-p)-k= -p*k-k*p+p*k*p := by noncomm_ring

theorem fixed_start {R : Type*} [Ring R] (k p : R) (h : p*p=p) :
    (1-p)*k*(1-p)*p=0 := by
  rw [mul_assoc,sub_mul 1 p p,one_mul,h,sub_self,mul_zero]

theorem perturbation_lower (x y z e a : ℝ) (h : y ≤ x+z+e)
    (u : a ≤ y) (w : z+e ≤ a/2) : a/2 ≤ x := by linarith

end Joint70
#print axioms Joint70.projection_budget
#print axioms Joint70.double_square
#print axioms Joint70.ridge_square
#print axioms Joint70.ridge_min
#print axioms Joint70.shift_overlap
#print axioms Joint70.resolvent_factor
#print axioms Joint70.poisson_even
#print axioms Joint70.poisson_ratio
#print axioms Joint70.positive_density
#print axioms Joint70.shell_separation
#print axioms Joint70.scaled_lag
#print axioms Joint70.degree_margin
#print axioms Joint70.translate_sum
#print axioms Joint70.cosine_split
#print axioms Joint70.real_energy
#print axioms Joint70.core_log
#print axioms Joint70.oscillation_cost
#print axioms Joint70.signed_distance
#print axioms Joint70.remove_pole
#print axioms Joint70.truncation_identity
#print axioms Joint70.denominator_remainder
#print axioms Joint70.tail_degree
#print axioms Joint70.low_band_contradiction
#print axioms Joint70.line_mass
#print axioms Joint70.count_budget
#print axioms Joint70.maximal_hit
#print axioms Joint70.signed_square
#print axioms Joint70.shifted_mass
#print axioms Joint70.normalized_lower
#print axioms Joint70.joint_cost
#print axioms Joint70.variance_drop
#print axioms Joint70.thermal_deficit
#print axioms Joint70.sharp_overlap
#print axioms Joint70.positive_match
#print axioms Joint70.boolean_variance
#print axioms Joint70.variance_floor
#print axioms Joint70.tag_covariance
#print axioms Joint70.product_derivative
#print axioms Joint70.skew_derivative
#print axioms Joint70.compression
#print axioms Joint70.fixed_start
#print axioms Joint70.perturbation_lower
