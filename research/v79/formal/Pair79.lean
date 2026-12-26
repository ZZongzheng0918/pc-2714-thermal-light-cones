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

/- Auxiliary algebra only. No claim of a formal light-cone theorem. -/
noncomputable section
namespace Joint79
open Finset

theorem shared_edge (a b p q : ℝ) :
    a*(p-q)+b*(q-p)=(a-b)*(p-q) := by ring

theorem operational_pair (x y a b : ℝ) (h : x*b=y*a) :
    (x-y)*(a+b)=x*a-y*b := by nlinarith

theorem shared_slope (d K m a e : ℝ)
    (hd : d ≤ m) (he : e ≤ a*(2*d+K*m)) (ha : 0 ≤ a) :
    e ≤ a*((2+K)*m) := by
  apply le_trans he
  exact mul_le_mul_of_nonneg_left (by linarith) ha

theorem surplus (a b c m k : ℝ) (h : a-b ≤ c*m)
    (g : (c+k)*m ≤ a) : k*m ≤ b := by nlinarith

theorem balance (x p q t : ℝ) (h : t*(p+q)=p-q) :
    x*t*p+x*t*q=x*p-x*q := by
  calc
    _ = x*(t*(p+q)) := by ring
    _ = x*p-x*q := by rw [h]; ring

theorem thermal_pair (q t p x : ℝ) (h : q=t*t*p) :
    x*(p-q)=x*(1-t^2)*p := by rw [h]; ring

theorem real_projection (t x y : ℝ) :
    (x+t*y) + t*(t*x+t*t*y)=(1+t^2)*(x+t*y) := by ring

theorem orth_residual (t x y : ℝ) :
    ((1+t^2)*x-(x+t*y))+t*((1+t^2)*y-t*(x+t*y))=0 := by ring

theorem k_energy (x k t m : ℝ) (h : k^2=x*t) :
    (k*m)^2=x*t*m^2 := by rw [mul_pow,h]

theorem even_diagonal (x b f t c : ℝ) (ht : t=c*b) (hf : f^2*b=x) :
    x*x*c-x*f*f*t=0 := by
  rw [ht]
  calc
    _ = x*c*(x-f^2*b) := by ring
    _ = 0 := by rw [hf]; ring

theorem primitive_sign (x y a b : ℝ) (hab : a= -((x-y)^2*b)) :
    -(y-x)^2*b=a := by rw [hab]; ring

theorem imbalance (a b e p : ℝ) (h : p*(a-b)=e) :
    p*(a+b)-e=2*p*b := by rw [← h]; ring

theorem polarization (a b c : ℝ) :
    (a+b+2*c)/4-(a+b-2*c)/4=c := by ring

theorem common_mass (a b c : ℝ) :
    (a+b+2*c)/4+(a+b-2*c)/4=(a+b)/2 := by ring

theorem contrast (x y d : ℝ) (h : x-y ≤ d) (g : y-x ≤ d) :
    (x-y)^2 ≤ d^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]

theorem sqrt_transfer (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x-y)^2 ≤ |x^2-y^2| := by
  rcases le_total x y with h|h
  · have e:=neg_le_abs (x^2-y^2)
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
  · have e:=le_abs_self (x^2-y^2)
    nlinarith [mul_nonneg hy (sub_nonneg.mpr h)]

theorem joint_lift (x y a b : ℝ) :
    (x-y)^2 ≤ 3*((x-a)^2+(a-b)^2+(b-y)^2) := by
  nlinarith [sq_nonneg ((x-a)-(a-b)), sq_nonneg ((a-b)-(b-y)),
    sq_nonneg ((x-a)-(b-y))]

theorem binary_sign (x y : ℝ) :
    (x^2-y^2)^2 ≤ 2*(x^2+y^2)*(x-y)^2 := by
  nlinarith [sq_nonneg ((x-y)^2)]

theorem forward_response (b d s : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    b*d*s ≤ b*(max d 0)*s := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left d 0) hb) hs

theorem finite_joint {ι : Type*} (s : Finset ι) (d a : ι → ℝ)
    (h : ∀ i ∈ s, (d i)^2 ≤ a i) (B : ℝ) (g : ∑ i ∈ s, a i ≤ B) :
    ∑ i ∈ s, (d i)^2 ≤ B := by
  exact le_trans (Finset.sum_le_sum h) g

theorem common_actuator {R : Type*} [Ring R] (L A x : R) :
    L*(A*x)-(A*x)*L = (L*A-A*L)*x + A*(L*x-x*L) := by
  noncomm_ring

theorem graph_cancel {R : Type*} [Ring R] (A B H x : R) (h : B*A=1) :
    B*(H*(A*x)-(A*x)*H)-(H*x-x*H)=(B*H*A-H)*x := by
  simp only [mul_sub, sub_mul, ← mul_assoc, h, one_mul]
  abel

end Joint79

#print axioms Joint79.shared_edge
#print axioms Joint79.operational_pair
#print axioms Joint79.shared_slope
#print axioms Joint79.surplus
#print axioms Joint79.balance
#print axioms Joint79.thermal_pair
#print axioms Joint79.real_projection
#print axioms Joint79.orth_residual
#print axioms Joint79.k_energy
#print axioms Joint79.even_diagonal
#print axioms Joint79.primitive_sign
#print axioms Joint79.imbalance
#print axioms Joint79.polarization
#print axioms Joint79.common_mass
#print axioms Joint79.contrast
#print axioms Joint79.sqrt_transfer
#print axioms Joint79.joint_lift
#print axioms Joint79.binary_sign
#print axioms Joint79.forward_response
#print axioms Joint79.finite_joint
#print axioms Joint79.common_actuator
#print axioms Joint79.graph_cancel
