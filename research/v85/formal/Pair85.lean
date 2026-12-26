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

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Auxiliary algebra. There is no formalization here of the spin-chain theorem. -/
noncomputable section
namespace Orbit85
open Finset

theorem masked_column_split (a b c d : ℝ) (h : a ≤ b + c)
    (hb : b ≤ d) (hc : c ≤ d) : a ≤ 2*d := by linarith

theorem double_power (x m C : ℝ) (hx : 0 < x)
    (hs : x^2 ≤ 2*C*x*m) : x ≤ 2*C*m := by
  apply le_of_mul_le_mul_right _ hx
  nlinarith

theorem product_exponents (u t : ℝ) (h : t = 1/2-u) :
    1/2+u+t=1 := by linarith

theorem cutoff_weight (s u b δ : ℝ) (h : s=b*u+δ) :
    s-b*u=δ := by linarith

theorem shell_gain (u : ℝ) :
    -(3:ℝ)/2 + (1/2+u) = -1+u := by ring

theorem large_scales (v u : ℝ) (hu : u < 1)
    (hv : (1/2-u)/(1-u) < v) : 1/2-u + v*(-1+u) < 0 := by
  have h := (div_lt_iff₀ (by linarith : 0 < 1-u)).mp hv
  linarith

theorem summed_transfer (a : ℝ) :
    -(3:ℝ)/2+(1/2-a)+1 = -a := by ring

theorem sender_receiver (x y z : ℝ) :
    2*x*(y*z) ≤ x^2+(y*z)^2 := by nlinarith [sq_nonneg (x-y*z)]

theorem nested_mass (a b c : ℝ) :
    c - b + (b-a) = c-a := by ring

theorem log_convex_close (x y z t : ℝ) (h : x ≤ (1-t)*y+t*z)
    (hz : z ≤ x+1) (ht : 0 ≤ t) : (1-t)*(x-y) ≤ t := by
  linarith [mul_le_mul_of_nonneg_left hz ht]

theorem mark_budget (A B U V e d : ℝ)
    (he : 0 ≤ e) (hB : 0 ≤ B) (hd : A-B ≤ d)
    (hu : U ≤ (1+e)*A) (hv : B/(1+e) ≤ V) :
    U-V ≤ (1+e)*d+3*e*B := by
  have h : 0 < 1+e := by linarith
  have h1 : (1-e)*B ≤ B/(1+e) := by
    rw [le_div_iff₀ h]
    nlinarith [mul_nonneg (sq_nonneg e) hB]
  linarith [mul_nonneg he hB, mul_le_mul_of_nonneg_left hd h.le]

theorem correlation_closure (K r : ℝ) (hr : r ≤ 1/2)
    (hk : 0 ≤ K) (hyp : K ≤ 1+r*K) : K ≤ 2 := by
  linarith [mul_le_mul_of_nonneg_right hr hk]

theorem kms_flip {R : Type*} [Ring R] (Q P W Z : R)
    (hw : P*W = -(W*P)) (hp : P*P = 1) (hz : P*Z = Z*P) :
    (Q-P)*W*P*Z = Q*W*Z*P + W*Z := by
  have h : P*W*P = -W := by rw [hw, neg_mul, mul_assoc, hp, mul_one]
  rw [sub_mul, sub_mul, h, sub_neg_eq_add, add_mul, mul_assoc (Q*W) P Z, hz,
      ← mul_assoc]

theorem anticommuting_rotation {R : Type*} [Ring R] (A B C : R)
    (h : A*B = -(B*A)) (hs : A*A+B*B=C) : (A+B)*(A+B)=C := by
  rw [add_mul, mul_add, mul_add, h, ← hs]
  rw [← add_assoc, add_assoc (A*A), neg_add_cancel, add_zero]

theorem sign_average (x y : ℝ) :
    ((x+y)^2+(x-y)^2)/2 = x^2+y^2 := by ring

theorem bilinear_stability (A B C u v : ℝ)
    (h₁ : A-B ≤ u) (h₂ : B-C ≤ v) : A-C ≤ u+v := by linarith

theorem annulus_gap (d D : ℝ) (hd : 0 < d) (h : 32*d ≤ D) :
    d/4+2*d < D/8 := by linarith

theorem containing_shell (d r : ℝ) (hd : 0 < d)
    (hr : d/8 ≤ r) (hs : r ≤ d/4) :
    r+d ≤ 5*d/4 ∧ 3*d/2 < r+2*d := by constructor <;> linarith

theorem hook_bound (k t : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    ((k+1)*t-1)*((k+1)*t) ≤ (k+1)^2*t^2 := by
  nlinarith [mul_nonneg hk ht]

theorem probe_ratio (r g v t : ℝ) (hr : 0 < r) (_hg : 0 < g)
    (ht : 0 ≤ t) (hv : v ≤ 3*r^2*g) : v*t/(3*r) ≤ r*g*t := by
  rw [div_le_iff₀ (by positivity : 0 < 3*r)]
  linarith [mul_le_mul_of_nonneg_right hv ht]

end Orbit85

#print axioms Orbit85.masked_column_split
#print axioms Orbit85.double_power
#print axioms Orbit85.product_exponents
#print axioms Orbit85.cutoff_weight
#print axioms Orbit85.shell_gain
#print axioms Orbit85.large_scales
#print axioms Orbit85.summed_transfer
#print axioms Orbit85.sender_receiver
#print axioms Orbit85.nested_mass
#print axioms Orbit85.log_convex_close
#print axioms Orbit85.mark_budget
#print axioms Orbit85.correlation_closure
#print axioms Orbit85.kms_flip
#print axioms Orbit85.anticommuting_rotation
#print axioms Orbit85.sign_average
#print axioms Orbit85.bilinear_stability
#print axioms Orbit85.annulus_gap
#print axioms Orbit85.containing_shell
#print axioms Orbit85.hook_bound
#print axioms Orbit85.probe_ratio
