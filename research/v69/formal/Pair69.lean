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

/- Auxiliary identities and scalar implications for note 69. -/
noncomputable section
namespace Joint69

theorem last_segment (s t b r : ℝ) (h : s ≤ 2*r) (g : t ≤ b) :
    s+t ≤ 2*r+b := by linarith

theorem both_ends (x y b r : ℝ) (h : x ≤ 2*r) (g : y ≤ 2*r+b) :
    x+y ≤ 4*r+b := by linarith

theorem sender_gap (r G F R C : ℝ) (h : r ≤ F-R)
    (g : |G-(F-R)| ≤ C) : r-C ≤ G := by
  linarith [(abs_le.mp g).1]

theorem receiver_gap (r C G F : ℝ) (h : r-C ≤ G) (g : F ≤ r/2)
    (u : 4*C ≤ r) : r/4 ≤ G-F := by linarith

theorem scale_tail (r B x : ℝ) (h : r ≤ B*(1+x)) :
    7*r ≤ 8*B*(1+x)-r := by linarith

theorem late_mass (F R r l : ℝ) (h : r/2 ≤ F) (g : R ≤ l) :
    r/2-l ≤ F-R := by linarith

theorem delayed_budget (F R l : ℝ) (h : l ≤ F) (g : R ≤ l/2) :
    l/2 ≤ F-R := by linarith

theorem order_two {R : Type*} [Ring R] (a b x : R) :
    x-a*b*x=(x-a*x)+a*(x-b*x) := by noncomm_ring

theorem order_three {R : Type*} [Ring R] (a b c x : R) :
    x-a*b*c*x=(x-a*x)+a*(x-b*x)+a*b*(x-c*x) := by noncomm_ring

theorem through_tree {R : Type*} [Ring R] (f t u b g : R) :
    f*t*u*b-t*u*b*g=(f*t-t*f)*u*b+t*(f*u*b-u*b*g) := by noncomm_ring

theorem through_rotation {R : Type*} [Ring R] (f u b g a : R) :
    f*u*b-u*b*g=(f*u-u*a)*b+u*(a*b-b*g) := by noncomm_ring

theorem square_move {R : Type*} [Ring R] (f a g : R) :
    f*f*a-a*g*g=f*(f*a-a*g)+(f*a-a*g)*g := by noncomm_ring

theorem joint_min (x a b c : ℝ) (ha : x ≤ a) (hb : x ≤ b) (hc : x ≤ c) :
    x ≤ min a (min b c) := le_min ha (le_min hb hc)

theorem packet_pair (p r : ℝ) :
    (p+r)^2+(p-r)^2=2*(p^2+r^2) := by ring

theorem triangle_rows (i j b : ℝ) (h : j ≤ i) (g : b ≤ j) :
    b ≤ i := le_trans g h

theorem triangle_strict (i j b : ℝ) (h : j ≤ i) (g : b < j) :
    b < i := lt_of_lt_of_le g h

theorem dyadic_step (a b C : ℝ) (ha : 0 < a) (h : a^2 ≤ 2*C*b*a) :
    a ≤ 2*C*b := by
  apply le_of_mul_le_mul_right _ ha
  nlinarith

theorem purity_defect (a p : ℝ) :
    (1-a)*a-a*(1-a)*(2*p-1)^2=4*a*(1-a)*p*(1-p) := by ring

theorem flip_ratio (h R C : ℝ) (hr : 0 < R) (q : h*(R-1/R) ≤ C) :
    h*(R^2-1) ≤ C*R := by
  field_simp at q
  nlinarith

theorem shifted_kernel (x : ℝ) :
    (1-x)^2=3/2-2*x+(2*x^2-1)/2 := by ring

theorem annulus_cost (a b c d : ℝ) (u : b ≤ a/4) (v : c ≤ a/4)
    (w : d ≤ a/4) : a/4 ≤ a-b-c-d := by linarith

theorem inverse_scale (a b s : ℝ) (hs : 0 < s) (h : s*a ≤ b) :
    a ≤ b/s := by apply (le_div_iff₀ hs).mpr; linarith

theorem cutoff_absolute (x y : ℝ) : (x-y)^2 ≤ 2*x^2+2*y^2 := by
  nlinarith [sq_nonneg (x+y)]

theorem high_low_center (x y c p q : ℝ) (g : p ≤ q)
    (h : x ≤ c) : (y-x)*p ≤ (y-c)*p+(c-x)*q := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]

theorem disjoint_outcome {R : Type*} [Ring R] (p q : R) (h : p*p=p) :
    p*((1-p)*q)=0 := by
  rw [← mul_assoc, mul_sub, mul_one, h, sub_self, zero_mul]

theorem fallback_sum {R : Type*} [Ring R] (p q : R) :
    p+(1-p)*q+(1-p)*(1-q)=1 := by noncomm_ring

theorem hit_mass (m q e : ℝ) (h : m*q ≤ e) (g : 0 ≤ m*q) :
    m^2*q^2 ≤ e^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ e+m*q by linarith)]

theorem triple_count (m q : ℝ) :
    m*(q+m*q^2+m^2*q^3)=m*q+(m*q)^2+(m*q)^3 := by ring

theorem sign_cross (x y : ℝ) : ((x+y)^2+(x-y)^2)/2=x^2+y^2 := by ring

theorem sign_selection (a b k z c : ℝ) (g : 0 ≤ k*b) (u : 0 ≤ z)
    (h : c ≤ a-k*b-z) : c ≤ a := by linarith

theorem small_bad (a b k z c : ℝ) (g : 0 ≤ c) (u : 0 ≤ z)
    (h : c ≤ a-k*b-z) : k*b ≤ a := by linarith

theorem short_time_distance (d v s x y : ℝ) (g : x-y ≤ d+v*s+d) :
    (x-y-v*s)/2 ≤ d := by linarith

theorem commutator_rule {R : Type*} [Ring R] (h a b : R) :
    h*(a*b)-a*b*h=(h*a-a*h)*b+a*(h*b-b*h) := by noncomm_ring

theorem test_derivative {R : Type*} [Ring R] (h d g l : R) (w : h*g=g*h) :
    h*(d*g*l)-(d*g*l)*h=(h*d-d*h)*g*l+d*g*(h*l-l*h) := by
  have e : d*(h*g)*l=d*(g*h)*l := by rw [w]
  calc
    _ = (h*d-d*h)*g*l+d*g*(h*l-l*h)+d*(h*g)*l-d*(g*h)*l := by noncomm_ring
    _ = _ := by rw [e, add_sub_cancel_right]

theorem compress_response {R : Type*} [Ring R] (s r bi bo : R) :
    (s+r)*bi-bo*(s+r)=s*bi-bo*s+(r*bi-bo*r) := by noncomm_ring

theorem dominant_signal (x s r : ℝ) (g : 0 ≤ s) (h : x ≤ 1/4)
    (u : 10*r ≤ s) : s ≤ 2*s*(1-x)-2*r := by
  nlinarith [mul_nonneg g (show 0 ≤ 1/4-x by linarith)]

theorem union_power (m q : ℝ) (d : ℕ) : m^d*q^d=(m*q)^d := by rw [mul_pow]

theorem conditioned_distance (e a b l s c : ℝ)
    (h : s*b ≤ e+a) (u : a ≤ l*b) (g : l+1 ≤ s) (w : 0 ≤ b)
    (v : e ≤ c) : b ≤ c := by
  nlinarith [mul_nonneg (sub_nonneg.mpr g) w]

end Joint69
#print axioms Joint69.last_segment
#print axioms Joint69.both_ends
#print axioms Joint69.sender_gap
#print axioms Joint69.receiver_gap
#print axioms Joint69.scale_tail
#print axioms Joint69.late_mass
#print axioms Joint69.delayed_budget
#print axioms Joint69.order_two
#print axioms Joint69.order_three
#print axioms Joint69.through_tree
#print axioms Joint69.through_rotation
#print axioms Joint69.square_move
#print axioms Joint69.joint_min
#print axioms Joint69.packet_pair
#print axioms Joint69.triangle_rows
#print axioms Joint69.triangle_strict
#print axioms Joint69.dyadic_step
#print axioms Joint69.purity_defect
#print axioms Joint69.flip_ratio
#print axioms Joint69.shifted_kernel
#print axioms Joint69.annulus_cost
#print axioms Joint69.inverse_scale
#print axioms Joint69.cutoff_absolute
#print axioms Joint69.high_low_center
#print axioms Joint69.disjoint_outcome
#print axioms Joint69.fallback_sum
#print axioms Joint69.hit_mass
#print axioms Joint69.triple_count
#print axioms Joint69.sign_cross
#print axioms Joint69.sign_selection
#print axioms Joint69.small_bad
#print axioms Joint69.short_time_distance
#print axioms Joint69.commutator_rule
#print axioms Joint69.test_derivative
#print axioms Joint69.compress_response
#print axioms Joint69.dominant_signal
#print axioms Joint69.union_power
#print axioms Joint69.conditioned_distance
