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

/- Local algebra for Note 86. No spin-chain theorem is formalized here. -/
noncomputable section
namespace Orbit86
open Finset

theorem two_scales (a b g : ℝ) (hg : 0 ≤ g) :
    2*g*a*b ≤ g*a^2+g*b^2 := by
  nlinarith [mul_nonneg hg (sq_nonneg (a-b))]

theorem ordered_pair_cost (d D x y : ℝ) (hD : 0 < D) (hd : 0 ≤ d) :
    2*(d/D)*x*y ≤ (d/D)*(x^2+y^2) := by
  have h := two_scales x y (d/D) (div_nonneg hd hD.le)
  linarith

theorem three_lines_exponent :
    ((8:ℝ)-1)/8*(3/2)=21/16 := by norm_num

theorem kernel_quotient (x y p : ℝ) :
    (x + p*y)/(1+p^2) = x/(1+p^2)+p/(1+p^2)*y := by
  have h : (1:ℝ)+p^2 ≠ 0 := by positivity
  field_simp

theorem contraction (M C b : ℝ) (hM : 0 ≤ M) (h : M ≤ C+b*M)
    (hb : b ≤ 1/2) : M ≤ 2*C := by
  linarith [mul_le_mul_of_nonneg_right hb hM]

theorem reset_complement {R : Type*} [Ring R] (U P Z : R) :
    U*P*Z + U*(1-P)*Z = U*Z := by noncomm_ring

theorem off_diagonal {R : Type*} [Ring R] (P Q K : R) (h : P + Q = 1) :
    K - (P*K*P+Q*K*Q) = P*K*Q+Q*K*P := by
  have g : (P+Q)*K*(P+Q) = K := by rw [h, one_mul, mul_one]
  calc
    _ = (P+Q)*K*(P+Q)-(P*K*P+Q*K*Q) := by rw [g]
    _ = _ := by noncomm_ring

theorem source_support {R : Type*} [Ring R] (P Q K X : R)
    (hp : P*X=X) (hq : Q*X=0) (h : P+Q=1) :
    (K-(P*K*P+Q*K*Q))*X=Q*K*X := by
  rw [off_diagonal P Q K h, add_mul, mul_assoc (P*K) Q X, hq,
      mul_zero, zero_add, mul_assoc (Q*K) P X, hp]

theorem late_part {R : Type*} [Ring R] (P Q U V X Y : R)
    (h : P+Q=1) (ht : U*X=Y) :
    Q*Y-V*Q*X = U*(P*X)-P*Y+(U-V)*(Q*X) := by
  have he : Q=1-P := by rw [← h]; noncomm_ring
  rw [he, ← ht]
  noncomm_ring

theorem protected_pairing (a b c d : ℝ) (hc : a-b ≤ d) (hf : c ≤ a-b) : c ≤ d := by
  exact hf.trans hc

theorem capped_pressure (v r top neg m : ℝ)
    (ht : 0 ≤ top) (hn : 0 ≤ neg) (ht' : top ≤ m) (hn' : neg ≤ m)
    (h : v=r+neg-top) : r-m ≤ v ∧ v ≤ r+m := by constructor <;> linarith

theorem test_shift (p q b : ℝ) (hp : p-q ≤ b) (hq : q-p ≤ b) :
    -b ≤ p-q ∧ p-q ≤ b := by constructor <;> linarith

theorem reverse_power (d s n c B : ℝ) (hs : 0 < s) (hn : 0 < n)
    (hc : 0 < c) (h : d^2 ≤ c*(s/n)*B) : n*d^2/(s*c) ≤ B := by
  rw [div_le_iff₀ (by positivity : 0 < s*c)]
  have g := mul_le_mul_of_nonneg_left h hn.le
  field_simp at g
  nlinarith

theorem contradiction_threshold (d w p c C : ℝ)
    (hp : 0 < p) (hl : c*p*w^2 ≤ d) (hu : d ≤ C/p) :
    c*(p*w)^2 ≤ C := by
  have hh := (le_div_iff₀ hp).mp (hl.trans hu)
  nlinarith

theorem quadratic_average (x y : ℝ) :
    ((x+y)^2+(x-y)^2)/2=x^2+y^2 := by ring

theorem odd_unitary {R : Type*} [Ring R] (A B : R)
    (ha : A*B= -(B*A)) (hb : A*A+B*B=1) :
    (A+B)*(A+B)=1 := by
  rw [add_mul, mul_add, mul_add, ha, ← hb]
  rw [← add_assoc, add_assoc (A*A), neg_add_cancel, add_zero]

theorem repair_margin (b q u v h : ℝ) (h1 : b ≤ u+v)
    (h2 : 4*u ≤ h) (h3 : 4*v ≤ h) (he : h-b ≤ q) : h/2 ≤ q := by
  linarith

end Orbit86

#print axioms Orbit86.two_scales
#print axioms Orbit86.ordered_pair_cost
#print axioms Orbit86.three_lines_exponent
#print axioms Orbit86.kernel_quotient
#print axioms Orbit86.contraction
#print axioms Orbit86.reset_complement
#print axioms Orbit86.off_diagonal
#print axioms Orbit86.source_support
#print axioms Orbit86.late_part
#print axioms Orbit86.protected_pairing
#print axioms Orbit86.capped_pressure
#print axioms Orbit86.test_shift
#print axioms Orbit86.reverse_power
#print axioms Orbit86.contradiction_threshold
#print axioms Orbit86.quadratic_average
#print axioms Orbit86.odd_unitary
#print axioms Orbit86.repair_margin
