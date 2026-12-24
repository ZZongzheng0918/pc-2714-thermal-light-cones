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

/- Auxiliary algebra for the spectral localization and rank proof.
   The finite-dimensional operator estimates are in the paper. -/
noncomputable section
namespace Joint71
open Finset

theorem source_sign (b x : ℂ) :
    x + Complex.I*b = Complex.I*(b-Complex.I*x) := by
  rw [mul_sub, ← mul_assoc, Complex.I_mul_I]; ring

theorem even_odd (b x : ℝ) (h : 0 < b) :
    x/(b^2+x^2) = x/b*(b/(b^2+x^2)) := by
  field_simp

theorem filter_mass (m q y : ℝ) (h : 0 < m) :
    q-(m*q-y)/m=y/m := by field_simp; ring

theorem normalized_shift (p q d : ℝ) :
    (p-q)^2*d-p^2*d=d*(q^2-2*p*q) := by ring

theorem opposite_shifts (a x y : ℝ) :
    (a+x)*(a-y)-(a-x)*(a+y)=2*a*(x-y) := by ring

theorem skew_cross (p q : ℝ) (h : q= -p) :
    -p+q= -2*p := by linarith

theorem skew_wedge (a b c d : ℝ) :
    -(a*d-c*b)+(b*c-d*a)= -2*(a*d-c*b) := by ring

theorem square_change (a x y : ℝ) :
    a*x^2-a*y^2=a*(x+y)*(x-y) := by ring

theorem second_slot (p r q y : ℝ) (h : q^2 ≤ p)
    (k : y^2 ≤ r^2*q^2) : (2*y)^2 ≤ 4*p*r^2 := by
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg r)]

theorem survivor (m g c : ℝ) (h : c ≤ m) (k : g ≤ c/2) :
    c/2 ≤ m-g := by linarith

theorem three_tests (a b c p : ℝ) (ha : a ≤ p/6) (hb : b ≤ p/6)
    (hc : c ≤ p/6) : p/2 ≤ p-(a+b+c) := by linarith

theorem kernel_probability (b w : ℝ) (h : 0 < b) :
    0 ≤ b^2/(b^2+w^2) ∧ b^2/(b^2+w^2) ≤ 1 := by
  have d : 0 < b^2+w^2 := by positivity
  exact ⟨by positivity, (div_le_one d).mpr (by nlinarith [sq_nonneg w])⟩

theorem weighted_pair (a b x y : ℝ) :
    (a+b)*(a*x^2+b*y^2)-(a*x+b*y)^2=a*b*(x-y)^2 := by ring

theorem weighted_bound (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*x+b*y)^2 ≤ (a+b)*(a*x^2+b*y^2) := by
  have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))
  linarith [weighted_pair a b x y]

theorem shift_bin (x y a b d : ℝ) (h : b ≤ a) (g : 0 ≤ d) :
    x*a+y*b ≤ (x+d)*a+(y-d)*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) g]

theorem head_tail (a c m M : ℝ) (h : c ≤ m) (k : 0 ≤ M) :
    2*a+2*M*c ≤ 2*a+2*M*m := by nlinarith [mul_nonneg k (sub_nonneg.mpr h)]

theorem split_square (a d : ℝ) : (a+d)^2 ≤ 2*a^2+2*d^2 := by
  nlinarith [sq_nonneg (a-d)]

theorem sum_squares_step (x y a b : ℝ) :
    (x^2+y^2)*(a^2+b^2)-(x*a+y*b)^2=(x*b-y*a)^2 := by ring

theorem ordered_step (p q a b : ℝ) (h : q ≤ p) (g : b ≤ a) :
    p*b+q*a ≤ p*a+q*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]

theorem nested_projection (a b x y : ℝ) :
    (a-b)*x+b*(x+y)=a*x+b*y := by ring

theorem bin_summation {ι : Type*} (s : Finset ι) (a f g : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, a i * f i ≤ ∑ i ∈ s, a i * g i := by
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (ha i hi))

theorem same_window {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (m : ℝ) :
    ∑ i ∈ s, (x i - m*y i) = (∑ i ∈ s, x i) - m*∑ i ∈ s, y i := by
  rw [sum_sub_distrib, mul_sum]

theorem thermal_pair {R : Type*} [Ring R] (a b u v : R) (h : u*v=1) :
    (a*u)*(v*b)=a*b := by rw [mul_assoc, ← mul_assoc u, h, one_mul]

theorem left_weight {R : Type*} [Ring R] (w t y : R) (h : w*t=1) :
    w*(y*w)*t=w*y := by rw [mul_assoc, mul_assoc, h, mul_one]

theorem two_delays {R : Type*} [Ring R] (a b c d : R) :
    (a+b)*(c+d)=a*c+a*d+b*c+b*d := by noncomm_ring

theorem marginal_budget (x y d p q : ℝ)
    (h : x ≤ p) (g : y ≤ q) (k : 0 ≤ d) :
    d*(x+y) ≤ d*(p+q) := mul_le_mul_of_nonneg_left (add_le_add h g) k

theorem selfadjoint_cost (a b c h : ℝ) (hx : a ≤ b+c) (hb : b ≤ h) :
    a ≤ h+c := by linarith

theorem signed_mixture (x y z p : ℝ) :
    x = p*(x-z)+(1-p)*y+p*z+(1-p)*(x-y) := by ring

theorem signed_remainder (x y d p : ℝ) (h : |x-y| ≤ d)
    (a : 0 ≤ p) (b : p ≤ 1) :
    x ≤ p*x+(1-p)*y+d := by
  have r := abs_le.mp h
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr r.2),
             mul_nonneg a (le_trans (abs_nonneg _) h)]

theorem small_eigenvalues (c v m : ℝ) (h : m ≤ 4) (a : 0 ≤ c) (b : 0 ≤ v) :
    m*(c*v) ≤ 4*(c*v) := mul_le_mul_of_nonneg_right h (mul_nonneg a b)

theorem rank_threshold (a b c v : ℝ) (h : v ≤ a+b+c)
    (ha : a ≤ v/4) (hb : b ≤ v/4) : v/2 ≤ c := by linarith

theorem rank_demand (t s n r c : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hn : 0 < n) (h : c*(n/t) ≤ n/s*r) : c*s/t ≤ r := by
  field_simp at h ⊢
  nlinarith [mul_pos ht hn]

theorem count_demand (b d r s : ℝ) (hb : 0 < b)
    (h : d ≤ b*r) (g : b*s ≤ d) : s ≤ r := by nlinarith

theorem reflection_difference (a b c d : ℝ) :
    (a+b)*(c-d)-(a-b)*(c+d)=2*(b*c-a*d) := by ring

theorem commutator_sign {R : Type*} [Ring R] (a b : R) :
    -(b*a-a*b)=a*b-b*a := by noncomm_ring

theorem centered_derivative (x y z d : ℝ) :
    d*(x-z)-d*(y-z)=d*(x-y) := by ring

theorem derivative_error (a b d e : ℝ) (h : |a-b| ≤ e)
    (g : d+e ≤ b) : d ≤ a := by linarith [(abs_le.mp h).1]

theorem time_test (x y p c : ℝ) (h : x ≤ p) (g : y ≤ p)
    (k : 0 ≤ c) : c*(x+y) ≤ 2*c*p := by
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h g) k]

end Joint71
#print axioms Joint71.source_sign
#print axioms Joint71.even_odd
#print axioms Joint71.filter_mass
#print axioms Joint71.normalized_shift
#print axioms Joint71.opposite_shifts
#print axioms Joint71.skew_cross
#print axioms Joint71.skew_wedge
#print axioms Joint71.square_change
#print axioms Joint71.second_slot
#print axioms Joint71.survivor
#print axioms Joint71.three_tests
#print axioms Joint71.kernel_probability
#print axioms Joint71.weighted_pair
#print axioms Joint71.weighted_bound
#print axioms Joint71.shift_bin
#print axioms Joint71.head_tail
#print axioms Joint71.split_square
#print axioms Joint71.sum_squares_step
#print axioms Joint71.ordered_step
#print axioms Joint71.nested_projection
#print axioms Joint71.bin_summation
#print axioms Joint71.same_window
#print axioms Joint71.thermal_pair
#print axioms Joint71.left_weight
#print axioms Joint71.two_delays
#print axioms Joint71.marginal_budget
#print axioms Joint71.selfadjoint_cost
#print axioms Joint71.signed_mixture
#print axioms Joint71.signed_remainder
#print axioms Joint71.small_eigenvalues
#print axioms Joint71.rank_threshold
#print axioms Joint71.rank_demand
#print axioms Joint71.count_demand
#print axioms Joint71.reflection_difference
#print axioms Joint71.commutator_sign
#print axioms Joint71.centered_derivative
#print axioms Joint71.derivative_error
#print axioms Joint71.time_test
