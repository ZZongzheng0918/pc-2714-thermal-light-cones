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

/- Auxiliary algebra for research note 50. All analytical estimates remain external. -/
noncomputable section
namespace Joint50

theorem average_identity (a b c t : ℝ) :
    (c-a)/(2*t)=((b-a)/t+(c-b)/t)/2 := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem square_drop (a b : ℝ) :
    a^2+(b^2-a^2)/2-((a+b)/2)^2 = (a-(a+b)/2)^2 := by ring

theorem two_scales (x y z w : ℝ) :
    (x-y)+(y-z)+(z-w)=x-w := by ring

theorem cauchy_ratio (x a s : ℝ) :
    (s^2+(x+a)^2)-(s^2+x^2)=2*x*a+a^2 := by ring

theorem primitive_shift (r x y g : ℝ) (h : r = x-y) (k : g = y-x) :
    g = -r := by linarith

theorem resolvent_error {R : Type*} [Ring R] (a b p q x : R) :
    (1-b)*(q-p) = (x-(1-a)*p)-(x-(1-b)*q)+(b-a)*p := by
  noncomm_ring

theorem neumann_extension {R : Type*} [Ring R] (a p x e : R)
    (h : x-(1-a)*p=e) : x-(1-a)*(x+a*p)=a*e := by
  rw [← h]
  noncomm_ring

theorem quadratic_variation {R : Type*} [Ring R] [StarRing R] (d x p e : R)
    (h : star d=d) :
    (star x*p+star p*x-star p*d*p)-
    (star x*(p-e)+star (p-e)*x-star (p-e)*d*(p-e)) =
    star e*d*e + star (x-d*p)*e + star e*(x-d*p) := by
  simp only [star_sub, star_mul, h]
  noncomm_ring

theorem linear_cancellation {R : Type*} [Ring R] (p q a b : R) :
    p*(a+b)*q+p*(a-b)*q=p*a*q+p*a*q := by noncomm_ring

theorem energy_gain (d t a b : ℝ) (h : a ≥ d^2*3/4-t) (k : b ≥ -(d^2/4)-t) :
    a+b ≥ d^2/2-2*t := by linarith

theorem coefficient_transport {R : Type*} [Ring R] (a b x y : R) :
    (a-b)*(x+y)=a*x-b*x+(a*y-b*y) := by noncomm_ring

theorem spectral_bin (x a : ℝ) (h : -1 ≤ x) (k : x ≤ 1)
    (ha : 0 ≤ a) (hb : a ≤ 1) : 0 ≤ 1-(x-a)^2/4 := by
  nlinarith [mul_nonneg (show 0 ≤ 2-(x-a) by linarith) (show 0 ≤ 2+(x-a) by linarith)]

theorem spectral_filter (x : ℝ) (h : 0 ≤ x) (k : x ≤ 1) : x^2 ≤ x := by
  nlinarith [mul_nonneg h (sub_nonneg.mpr k)]

theorem mass_fraction (m c r v : ℝ) (h : v ≤ c+m+r) (hc : c ≤ v/4)
    (hr : r ≤ v/4) : v/2 ≤ m := by linarith

theorem average_discrepancy (a b x y : ℝ) :
    (a*x+b*y)^2 + (a*y-b*x)^2 = (a^2+b^2)*(x^2+y^2) := by ring

theorem nested_symbol {R : Type*} [Ring R] (x y z : R) :
    (x-y)+(y-z)=x-z := by noncomm_ring

theorem reverse_profile {R : Type*} [Ring R] [StarRing R] (p q v : R)
    (hp : star p=p) (hq : star q=q) :
    star (p*v*q)=q*star v*p := by simp only [star_mul, hp, hq, mul_assoc]

theorem shell_phase {R : Type*} [Ring R] (a b d u v : R) (h : u*v=1) :
    a*b-d*b = (a-d)*u*(v*b) := by
  rw [← mul_assoc, mul_assoc (a-d), h, mul_one, sub_mul]

theorem power_difference {R : Type*} [Ring R] (u v x y : R) :
    u*x-v*y=(u-v)*y+u*(x-y) := by noncomm_ring

theorem exponential_commutator {R : Type*} [Ring R] (a u v : R) :
    a*u*v-u*v*a = (a*u-u*a)*v+u*(a*v-v*a) := by noncomm_ring

theorem accumulated_drift {R : Type*} [Ring R] (x y z a b : R) :
    z-b*a*x=(z-b*y)+b*(y-a*x) := by noncomm_ring

theorem conjugate_difference {R : Type*} [Ring R] (u v a : R) (h : v*u=1) :
    v*(a*u-u*a)=v*a*u-a := by
  rw [mul_sub, ← mul_assoc, ← mul_assoc, h, one_mul]

theorem product_twists {R : Type*} [Ring R] (u v d t s f g : R)
    (hv : v*u=1) (hg : g*f=1) :
    (d*f*t*g*v)*(u*f*s*g)=d*f*t*s*g := by
  simp only [mul_assoc]
  rw [← mul_assoc v u, hv, one_mul, ← mul_assoc g f, hg, one_mul]

theorem transported_shift (a b c d w : ℝ) (h : w ≠ 0) (hd : d=(a-b)/w) :
    (c-b)/w=d+(c-a)/w := by
  rw [hd, ← add_div]
  field_simp
  ring

theorem positive_mass (x y : ℝ) :
    (x^2-y^2)^2=(x-y)^2*(x+y)^2 := by ring

theorem discarded_centers (a b c h : ℝ) (ha : a ≥ h) (hb : b ≤ h/2)
    (k : a=b+c) : c ≥ h/2 := by linarith

theorem projected_mass (p q e : ℝ) (h : p+q=1) (k : p ≤ e^2) :
    q ≥ 1-e^2 := by linarith

theorem travel_distance (a b t v w i j : ℝ) (h : i ≤ a+3*w+1)
    (k : j ≥ b-3*w-1) (u : b=a+v*t) : j-i ≥ v*t-6*w-2 := by linarith

theorem phase_shift_bound (x y t : ℝ) (h : x-y ≤ t) (k : y-x ≤ t) :
    (x-y)^2 ≤ t^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]

theorem sum_correlation (x y z : ℝ) :
    (x+y+z)^2-(x^2+y^2+z^2)=2*(x*y+x*z+y*z) := by ring

theorem signed_correction {R : Type*} [Ring R] (a b c d e v u : R) :
    (a+c-u*d*v)+u*(b+d-u*e*v)*v =
    a+u*b*v+c-u*u*e*(v*v) := by noncomm_ring

theorem transverse_bound (a b c d : ℝ) (h : a ≥ b-c) (k : b ≥ c) (hd : d ≥ 0) :
    a^2-d ≥ (b-c)^2-2*d := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+(b-c) by linarith)]

theorem remove_center {R : Type*} [Ring R] (a b c : R) : a-c-(b-c)=a-b := by
  noncomm_ring

theorem residual_difference {R : Type*} [Ring R] (p q a b x : R) :
    (p-q)*x-(a-b)*x=(p-a)*x-(q-b)*x := by noncomm_ring

theorem spin_variance (u s c : ℝ) (h : s^2+c^2=1) :
    u*(1-s^2)/2=u*c^2/2 := by
  have k : 1-s^2=c^2 := by linarith
  rw [k]

theorem higher_difference {R : Type*} [Ring R] (a d x : R) (h : d*x=0) :
    (a+d)*(a+d)*x-a*a*x=d*(a*x) := by
  rw [mul_assoc, add_mul a d x, h, add_zero, add_mul, mul_assoc a a x]
  noncomm_ring

/- A history may contain both observation and unitary steps. -/
open Finset

theorem forward_history {E : Type*} [MetricSpace E] (n : ℕ)
    (T : ℕ → E → E) (r a : ℕ → E) (d : ℕ → ℝ)
    (h : ∀ i < n, ∀ x y, dist (T i x) (T i y) ≤ dist x y)
    (step : ∀ i < n, a (i+1) = T i (a i))
    (err : ∀ i < n, dist (T i (r i)) (r (i+1)) ≤ d i) :
    dist (a n) (r n) ≤ dist (a 0) (r 0) + ∑ i ∈ range n, d i := by
  have bound : ∑ i ∈ range n, (dist (a (i+1)) (r (i+1)) - dist (a i) (r i))
      ≤ ∑ i ∈ range n, d i := by
    apply sum_le_sum
    intro i hi
    have k := mem_range.mp hi
    rw [step i k]
    linarith [dist_triangle (T i (a i)) (T i (r i)) (r (i+1)),
      h i k (a i) (r i), err i k]
  rw [sum_range_sub (fun i => dist (a i) (r i))] at bound
  linarith

theorem backward_history {E : Type*} [MetricSpace E] (n : ℕ)
    (T : ℕ → E → E) (r a : ℕ → E) (d : ℕ → ℝ)
    (h : ∀ i < n, ∀ x y, dist (T i x) (T i y) ≤ dist x y)
    (step : ∀ i < n, a i = T i (a (i+1)))
    (err : ∀ i < n, dist (T i (r (i+1))) (r i) ≤ d i) :
    dist (a 0) (r 0) ≤ dist (a n) (r n) + ∑ i ∈ range n, d i := by
  have bound : ∑ i ∈ range n, (-d i) ≤
      ∑ i ∈ range n, (dist (a (i+1)) (r (i+1)) - dist (a i) (r i)) := by
    apply sum_le_sum
    intro i hi
    have k := mem_range.mp hi
    rw [step i k]
    linarith [dist_triangle (T i (a (i+1))) (T i (r (i+1))) (r i),
      h i k (a (i+1)) (r (i+1)), err i k]
  rw [sum_neg_distrib, sum_range_sub (fun i => dist (a i) (r i))] at bound
  linarith

theorem survival_pair (a b e : ℝ) (h : a^2 ≤ a*b+e) :
    a^2-2*e ≤ b^2 := by nlinarith [sq_nonneg (a-b)]

theorem normalized_history (r u d t : ℝ) (h : r ≤ u + 2*d)
    (k : d ≤ t*r) (hr : 0 < r) : 1 - 2*t ≤ u/r := by
  rw [le_div_iff₀ hr]
  linarith



end Joint50
end

#print axioms Joint50.average_identity
#print axioms Joint50.square_drop
#print axioms Joint50.two_scales
#print axioms Joint50.cauchy_ratio
#print axioms Joint50.primitive_shift
#print axioms Joint50.resolvent_error
#print axioms Joint50.neumann_extension
#print axioms Joint50.quadratic_variation
#print axioms Joint50.linear_cancellation
#print axioms Joint50.energy_gain
#print axioms Joint50.coefficient_transport
#print axioms Joint50.spectral_bin
#print axioms Joint50.spectral_filter
#print axioms Joint50.mass_fraction
#print axioms Joint50.average_discrepancy
#print axioms Joint50.nested_symbol
#print axioms Joint50.reverse_profile
#print axioms Joint50.shell_phase
#print axioms Joint50.power_difference
#print axioms Joint50.exponential_commutator
#print axioms Joint50.accumulated_drift
#print axioms Joint50.conjugate_difference
#print axioms Joint50.product_twists
#print axioms Joint50.transported_shift
#print axioms Joint50.positive_mass
#print axioms Joint50.discarded_centers
#print axioms Joint50.projected_mass
#print axioms Joint50.travel_distance
#print axioms Joint50.phase_shift_bound
#print axioms Joint50.sum_correlation
#print axioms Joint50.signed_correction
#print axioms Joint50.transverse_bound
#print axioms Joint50.remove_center
#print axioms Joint50.residual_difference
#print axioms Joint50.spin_variance
#print axioms Joint50.higher_difference
#print axioms Joint50.forward_history
#print axioms Joint50.backward_history
#print axioms Joint50.survival_pair
#print axioms Joint50.normalized_history
