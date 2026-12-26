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

/- Auxiliary results for norm budgets, coherent samples and signed flux. -/
noncomputable section
namespace Joint78
open Finset

theorem saddle_gap (x y e : ℝ) (h : x^2 ≤ e + x*y) :
    x^2-y^2 ≤ 2*e := by nlinarith [sq_nonneg (x-y)]

theorem rounding_budget (a b c d w : ℝ) (h : a ≤ 2*b) (g : c ≤ 2*d)
    (hw : 0 ≤ w) : a+w*c ≤ 2*(b+w*d) := by
  nlinarith [mul_le_mul_of_nonneg_left g hw]

theorem symmetric_worst (x y B : ℝ) (h : x ≤ B) (j : y ≤ B) :
    (x+y)/2 ≤ B := by linarith

theorem saddle_certificate (a b c d : ℝ) (h : a ≤ c) (g : b ≤ d)
    (i : a ≤ d) (j : b ≤ c) : max a b ≤ min c d :=
  le_min (max_le h j) (max_le i g)

theorem old_register {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (r d : ℝ)
    (h : ∀ i ∈ s, r * a i ≤ b i) (g : ∑ i ∈ s, b i ≤ d) :
    r * ∑ i ∈ s, a i ≤ d := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum h).trans g

theorem squared_movement (a b : ℝ) :
    (a+b)^2 ≤ 2*a^2+2*b^2 := by nlinarith [sq_nonneg (a-b)]

theorem pulse_error (x y a b K : ℝ) (h : 0 ≤ K)
    (hx : x ≤ a) (hy : y ≤ b) : K*(x+y) ≤ K*(a+b) :=
  mul_le_mul_of_nonneg_left (add_le_add hx hy) h

theorem neighbor_difference {R : Type*} [Ring R] (a b c x y : R) :
    a*x + b*(y-x) + c*(-y) = (a-b)*x + (b-c)*y := by noncomm_ring

theorem delayed_derivative {R : Type*} [Ring R] (u d l x : R) :
    u*l*d*x - u*d*l*x = -(u*(d*l-l*d)*x) := by noncomm_ring

theorem source_adjacent {R : Type*} [Ring R] (a b l : R) :
    (a-b)*l-l*(a-b)=(a*l-l*a)-(b*l-l*b) := by noncomm_ring

theorem opposite_test {R : Type*} [Ring R] (f g a : R) :
    a-f*a*g=(1-f)*a+f*a*(1-g) := by noncomm_ring

theorem ordered_erase {R : Type*} [Ring R] (t a b x : R) :
    t*x-t*(1-b)*(1-a)*x = t*a*x + t*b*((1-a)*x) := by noncomm_ring

theorem middle_interval (a b c d l e : ℝ)
    (h : l ≤ d-a) (g : b-a ≤ e) (k : d-c ≤ e) :
    l-2*e ≤ c-b := by linarith

theorem translated_boundary {R : Type*} [Ring R] (z f x y : R)
    (h : y = z*(f-x)) : z*f = y + z*x := by rw [h]; noncomm_ring

theorem poisson_step (x y z : ℝ) (h : x-y ≤ (z-y)/3) :
    y+3*(x-y) ≤ z := by linarith

theorem gram_absorb (x y err : ℝ)
    (h : y-err ≤ x) (e : err ≤ y/2) : y/2 ≤ x := by linarith

theorem both_strings (s a b c : ℝ)
    (h : a+b=2*s) (g : b ≤ c*a + s) : s ≤ (1+c)*a := by nlinarith

theorem jet_tail (u v coeff x : ℝ)
    (h : u ≤ coeff*(x+v)) (g : 0 ≤ x) :
    u+v ≤ (1+coeff)*(x+v) := by nlinarith

theorem phase_pair (a b x y : ℝ) :
    (a*x+b*y)^2+(a*y-b*x)^2=(a^2+b^2)*(x^2+y^2) := by ring

theorem bin_count {ι : Type*} (s : Finset ι) (p c : ι → ℝ) (K : ℝ)
    (h : ∀ i ∈ s, K*c i ≤ p i) :
    K*(∑ i ∈ s, c i) ≤ ∑ i ∈ s, p i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

theorem two_slot_cost (x y z a b : ℝ)
    (h : x ≤ y+a) (g : y ≤ z+b) : x ≤ z+(a+b) := by linarith

theorem threshold_budget (p a q t u : ℝ) (hp : 0 < p) (ht : 0 < t)
    (h : u ≤ p) (g : t*p*q ≤ u-a) (ha : 0 ≤ a) : q ≤ 1/t := by
  apply (le_div_iff₀ ht).mpr
  apply le_of_mul_le_mul_left _ hp
  nlinarith

theorem tag_law {R : Type*} [Ring R] (a b u v : R)
    (ha : a*a=a) (hb : b*b=b) (hab : a*b=0) (hba : b*a=0)
    (hu : u*u=1) (hv : v*v=1) (ha' : u*a=a*u) (hb' : v*b=b*v)
    (g : u*b=b*u) (k : v*a=a*v) :
    (a*u+b*v)*(a*u+b*v)=a+b := by
  have ee (p q r s : R) (h : q*r=r*q) :
      p*q*(r*s) = p*r*(q*s) := by simp only [mul_assoc, ← mul_assoc q r s, h]
  rw [add_mul, mul_add, mul_add, ee a u a u ha', ee a u b v g,
    ee b v a u k, ee b v b v hb', ha, hb, hab, hba, hu, hv]
  simp

end Joint78

#print axioms Joint78.saddle_gap
#print axioms Joint78.rounding_budget
#print axioms Joint78.symmetric_worst
#print axioms Joint78.saddle_certificate
#print axioms Joint78.old_register
#print axioms Joint78.squared_movement
#print axioms Joint78.pulse_error
#print axioms Joint78.neighbor_difference
#print axioms Joint78.delayed_derivative
#print axioms Joint78.source_adjacent
#print axioms Joint78.opposite_test
#print axioms Joint78.ordered_erase
#print axioms Joint78.middle_interval
#print axioms Joint78.translated_boundary
#print axioms Joint78.poisson_step
#print axioms Joint78.gram_absorb
#print axioms Joint78.both_strings
#print axioms Joint78.jet_tail
#print axioms Joint78.phase_pair
#print axioms Joint78.bin_count
#print axioms Joint78.two_slot_cost
#print axioms Joint78.threshold_budget
#print axioms Joint78.tag_law
