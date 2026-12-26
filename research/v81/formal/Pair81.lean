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

/- Auxiliary identities for the resolvent and frequency estimates. -/
noncomputable section
namespace Joint81

theorem resolvent_even (x t : ℝ) :
    x/(1+t^2)+t*(t*(x/(1+t^2)))=x := by
  have h : 0 < 1+t^2 := by positivity
  field_simp

theorem clock_signs (x y c s : ℝ) :
    (c*x+s*y)+(c*x-s*y)=2*c*x ∧
    (c*x+s*y)-(c*x-s*y)=2*s*y := by
  constructor <;> ring

theorem similarity (a b c d x y : ℝ) :
    (x*b*y*c-y*a*x*d)=x*y*(b*c-a*d) := by ring

theorem real_wedge (a b c d t : ℝ) :
    (b+t*a)*c-a*(d+t*c)=b*c-a*d := by ring

theorem wedge_identity (a b c d : ℝ) :
    (b*c-a*d)^2+(a*c+b*d)^2=(a^2+b^2)*(c^2+d^2) := by ring

theorem hyperbolic_wedge (a b c d u v : ℝ) :
    (u*b)*(u*c)+(-v*a)*(v*d)-((u*a)*(u*d)+(v*b)*(-v*c)) =
    (u^2+v^2)*(b*c-a*d) := by ring

theorem clock_energy (a b c s : ℝ) (h : c^2-s^2=1) :
    (c*a)^2+(s*b)^2=a^2+s^2*(a^2+b^2) := by
  nlinarith only [congrArg (fun z : ℝ => z*a^2) h]

theorem exact_gap (a b x y : ℝ) :
    (a*x)*y-x*(b*y)=(a-b)*x*y := by ring

theorem pole_equation {R : Type} [Ring R] (a x y b : R)
    (h : a*x=y) (t : x+a*y=b) : a^2*x=b-x := by
  rw [sq,mul_assoc,h,← t]
  noncomm_ring

theorem decomposition (f l h : ℝ) :
    f*h*(1-l)+f*h*l+f*(1-h)=f := by ring

theorem plateau (f h : ℝ) : f*h*(1-1)=0 := by ring

theorem squared_sum (x y : ℝ) :
    (x+y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x-y)]

theorem cross_error (a b T : ℝ) (ht : 0 < T) :
    a*b ≤ (a^2+T^2*b^2)/(2*T) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*T)).2
  nlinarith [sq_nonneg (a-T*b)]

theorem level_weight (r k : ℝ) (hr : 0 < r) (hk : 0 < k) :
    r^2*k^4/(r*k^3)^2=1/k^2 := by
  field_simp

theorem retained (D H r k e : ℝ) (hd : 0 < D) (hr : 0 < r)
    (hk : 0 < k) (h : H ≤ D*r*k^4) (hh : 0 ≤ H)
    (he : e^2*(r*k^3)^2 ≤ H^2) :
    r*e^2/D ≤ H/k^2 := by
  have h1 : e^2*(r*k^3)^2 ≤ H*(D*r*k^4) :=
    le_trans he (by nlinarith [mul_le_mul_of_nonneg_left h hh])
  apply (div_le_div_iff₀ hd (by positivity : 0 < k^2)).2
  apply le_of_mul_le_mul_right _ (show 0 < r*k^4 by positivity)
  nlinarith only [h1]

theorem weak (D H r k g t : ℝ) (h : r*k^4*D ≤ H)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hg : g^2 ≤ D*t) :
    r*k^4*g^2 ≤ H*t := by
  calc
    _ ≤ r*k^4*(D*t) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (r*k^4*D)*t := by ring
    _ ≤ H*t := mul_le_mul_of_nonneg_right h ht

theorem scaled_quotient (x d s : ℝ) (hd : 0 < d) (hs : 0 < s) :
    (s*x)^2/(s^2*d)=x^2/d := by field_simp

theorem adaptive (g e D r : ℝ) (hd : 0 < D) (h : r*g^2 ≤ e*D) :
    r*g^2/D ≤ e := (div_le_iff₀ hd).2 h

theorem signed_loss (x y z b : ℝ) (h : b ≤ x+y+z)
    (hy : y ≤ b/4) (hz : z ≤ b/4) : b/2 ≤ x := by linarith

theorem rotation (a b c d x y : ℝ) :
    (x*a+y*b)*(x*d-y*c)-(x*b-y*a)*(x*c+y*d)=(x^2+y^2)*(a*d-b*c) := by ring

theorem second_difference (a b p q : ℝ) :
    (a-b)*(p-q)=a*p+b*q-a*q-b*p := by ring

theorem positive_bound (x y z : ℝ) (h : x ≤ y+z) (hz : 0 ≤ z) :
    max x 0 ≤ max y 0+z := by
  apply max_le
  · linarith [le_max_left y (0:ℝ)]
  · linarith [le_max_right y (0:ℝ)]

theorem contradiction_test (a b p w cost : ℝ) (ha : 0 < a)
    (hp : 0 < p) (lower : a*w^2/p ≤ cost) (upper : cost ≤ b/p) :
    w^2 ≤ b/a := by
  have h := (div_le_div_iff_of_pos_right hp).1 (le_trans lower upper)
  apply (le_div_iff₀ ha).2
  nlinarith

end Joint81

#print axioms Joint81.resolvent_even
#print axioms Joint81.clock_signs
#print axioms Joint81.similarity
#print axioms Joint81.real_wedge
#print axioms Joint81.wedge_identity
#print axioms Joint81.hyperbolic_wedge
#print axioms Joint81.clock_energy
#print axioms Joint81.exact_gap
#print axioms Joint81.pole_equation
#print axioms Joint81.decomposition
#print axioms Joint81.plateau
#print axioms Joint81.squared_sum
#print axioms Joint81.cross_error
#print axioms Joint81.level_weight
#print axioms Joint81.retained
#print axioms Joint81.weak
#print axioms Joint81.scaled_quotient
#print axioms Joint81.adaptive
#print axioms Joint81.signed_loss
#print axioms Joint81.rotation
#print axioms Joint81.second_difference
#print axioms Joint81.positive_bound
#print axioms Joint81.contradiction_test
