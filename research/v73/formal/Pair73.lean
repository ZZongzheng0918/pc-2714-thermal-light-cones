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

/- Auxiliary algebra for signed returns, receiver restrictions and the
   polynomial-frequency test. Operator estimates remain in the paper. -/
noncomputable section
namespace Joint73
section Algebra
variable {A : Type*} [Ring A]

theorem origin_split (a b c : A) :
    a+a-(b+c)=(a-b)+(a-c) := by noncomm_ring

theorem paired_reversal (x y : A) :
    (x-y)+(x-(-y))=x+x := by noncomm_ring

theorem signed_change (p q t s : A) :
    (t-p*t*p)-(s-q*s*q)=(t-s)-(p*t*p-q*s*q) := by noncomm_ring

theorem change_three (p q t s : A) :
    p*t*p-q*s*q=p*(t-s)*p+(p-q)*s*p+q*s*(p-q) := by noncomm_ring

theorem optical_complement (p t : A) :
    (1-p)*t*(1-p)=t-p*t-t*p+p*t*p := by noncomm_ring

theorem square_error (d e t : A) :
    (d+e)*t*(d+e)-d*t*d=e*t*d+d*t*e+e*t*e := by noncomm_ring

theorem inverse_order_step (x y r s : A) (h : x*r=1) (g : s*y=1) :
    x-y=x*(s-r)*y := by
    rw [mul_sub, sub_mul, mul_assoc x s y, g, h, one_mul, mul_one]

theorem fixed_embedding (v w x y : A) :
    v*x*w-v*y*w=v*(x-y)*w := by noncomm_ring

theorem skew_embedding (d q : A) :
    d-q*d*q=(1-q)*d+q*d*(1-q) := by noncomm_ring

theorem projector_center (q p : A) :
    q-q*p*q=q*(1-p)*q+(q-q*q) := by noncomm_ring

theorem projected_charge (q a b : A) :
    q*a*q-q*b*q=q*(a-b)*q := by noncomm_ring

theorem cancels_common (a b c : A) :
    (a+c)-(b+c)=a-b := by noncomm_ring

theorem causal_pair (v x u : A) (h : (1-u)*x=v) :
    u*x=x-v := by rw [← h]; noncomm_ring

theorem filtered_residual (t f a : A) :
    (t-f*t*f)*a=(1-f)*t*a+f*t*(1-f)*a := by noncomm_ring

theorem initial_difference (a b c : A) :
    a-b+(b-c)=a-c := by noncomm_ring

theorem support_flip (p a : A) (h : p*p=p) :
    p*(p*a*p)*p=p*a*p := by
    rw [← mul_assoc, ← mul_assoc, h, mul_assoc (p*a) p p, h]
end Algebra

theorem shift_center (t a b : ℝ) :
    -t-a-b+a=-(t+b) := by ring

theorem shift_center_right (t a b : ℝ) :
    -t-a-b+b=-(t+a) := by ring

theorem receiver_scale (q x : ℝ) (a : 0<q) (b : 0≤x) :
    (2*q)/(2*q+x)-q/(q+x)=q*x/((2*q+x)*(q+x)) := by
  have u : 0<2*q+x := by positivity
  have w : 0<q+x := by positivity
  field_simp
  ring

theorem spectral_leak (x y : ℝ) :
    (x+y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x-y)]

theorem dimension_free (x y a b : ℝ)
    (h : x ≤ a) (g : y ≤ b) : x+y ≤ a+b := by linarith

theorem moving_band (a b x y c : ℝ) (p : a ≤ b+x) (q : b ≤ y+c) :
    a-y ≤ x+c := by linarith

theorem geometric_charge (x y z : ℝ) (h : y ≥ 4*x) (u : 0 ≤ z) :
    2*x*z ≤ (y/2)*z := by
  apply mul_le_mul_of_nonneg_right _ u
  linarith

theorem positive_shift (x y : ℝ) (a : 0 ≤ y) (h : x ≤ y/2) :
    0 ≤ y-x := by linarith

theorem gram_discard (k h : ℝ) (a : 4*h ≤ 2*k) :
    k/2 ≤ k-h := by linarith

theorem inverse_budget (c f b e : ℝ) (a : c-b*e ≥ f) (p : 0 ≤ f) :
    b*e ≤ c := by linarith

theorem weak_occupation (w d e : ℝ) (h : w+d=1) (g : d ≤ e) :
    w ≥ 1-e := by linarith

theorem window_sampling (p q c : ℝ) (a : 0 ≤ c) (b : p ≤ q) :
    p*c ≤ q*c := mul_le_mul_of_nonneg_right b a

theorem early_extension (a b c : ℝ) (h : b ≥ 4) (p : a ≤ 2)
    (g : b-a ≤ c) : 2 ≤ c := by linarith

theorem finite_difference (x z : ℂ) :
    (1-z)*x=x-z*x := by ring

theorem root_shift (a z w : ℂ) (h : w=z*a) :
    w-z*a=0 := by rw [h,sub_self]

theorem causal_zero (t x : ℂ) :
    (1-t)*x+t*x=x := by ring

theorem three_point_response (a x : ℝ) :
    (a+x)-x/2-x/2=a := by ring

theorem spectral_tail_absorb (x y e : ℝ)
    (h : e ≤ x+y) (a : y ≤ e/2) : e/2 ≤ x := by linarith

theorem dual_identity (x p : ℝ) (h : p ≠ 0) :
    (x/p)*p=x := div_mul_cancel₀ x h

theorem joint_rank (a b n : ℝ) (h : a+b ≤ n) (p : 0 ≤ a) :
    b ≤ n := by linarith
end Joint73
end
#print axioms Joint73.origin_split
#print axioms Joint73.paired_reversal
#print axioms Joint73.signed_change
#print axioms Joint73.change_three
#print axioms Joint73.optical_complement
#print axioms Joint73.square_error
#print axioms Joint73.inverse_order_step
#print axioms Joint73.fixed_embedding
#print axioms Joint73.skew_embedding
#print axioms Joint73.projector_center
#print axioms Joint73.projected_charge
#print axioms Joint73.cancels_common
#print axioms Joint73.causal_pair
#print axioms Joint73.filtered_residual
#print axioms Joint73.initial_difference
#print axioms Joint73.support_flip
#print axioms Joint73.shift_center
#print axioms Joint73.shift_center_right
#print axioms Joint73.receiver_scale
#print axioms Joint73.spectral_leak
#print axioms Joint73.dimension_free
#print axioms Joint73.moving_band
#print axioms Joint73.geometric_charge
#print axioms Joint73.positive_shift
#print axioms Joint73.gram_discard
#print axioms Joint73.inverse_budget
#print axioms Joint73.weak_occupation
#print axioms Joint73.window_sampling
#print axioms Joint73.early_extension
#print axioms Joint73.finite_difference
#print axioms Joint73.root_shift
#print axioms Joint73.causal_zero
#print axioms Joint73.three_point_response
#print axioms Joint73.spectral_tail_absorb
#print axioms Joint73.dual_identity
#print axioms Joint73.joint_rank
