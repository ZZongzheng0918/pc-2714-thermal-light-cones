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

/- Auxiliary lemmas for the signed pair criterion, independent of spin inputs. -/
noncomputable section
namespace Joint82
open Finset

theorem pair_charge (u v y z : ℝ) :
    2 * (u*y)*(v*z) ≤ u^2*z^2 + v^2*y^2 := by
  nlinarith [sq_nonneg (u*z-v*y)]

theorem dual_row (z a d : ℝ) (hd : 0 < d) :
    2*z*a - d*z^2 ≤ a^2/d := by
  apply (le_div_iff₀ hd).2
  nlinarith [sq_nonneg (a-z*d)]

theorem dual_choice (a d : ℝ) (hd : 0 < d) :
    2*(a/d)*a - d*(a/d)^2 = a^2/d := by
  field_simp
  ring

theorem relation_bound {ι : Type*} (s : Finset ι) (A : ι → ι → ℝ)
    (u y : ι → ℝ) (B : ℝ) (pos : ∀ i j, 0 ≤ A i j)
    (sym : ∀ i j, A i j = A j i)
    (deg : ∀ i, (∑ j ∈ s, A i j * (u j)^2) ≤ B) :
    (∑ i ∈ s, ∑ j ∈ s, A i j * ((u i*y i)*(u j*y j))) ≤
    B * ∑ i ∈ s, (y i)^2 := by
  let f := fun i j => A i j * (u j)^2 * (y i)^2
  have hrow : (∑ i ∈ s, ∑ j ∈ s, f i j) ≤ B * ∑ i ∈ s, (y i)^2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum ?_
    intro i _
    dsimp [f]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (deg i) (sq_nonneg _)
  have hswap : (∑ i ∈ s, ∑ j ∈ s, f j i) = (∑ i ∈ s, ∑ j ∈ s, f i j) := by
    rw [Finset.sum_comm]
  have h : (∑ i ∈ s, ∑ j ∈ s, A i j * ((u i*y i)*(u j*y j))) ≤
      ∑ i ∈ s, ∑ j ∈ s, (f i j + f j i) / 2 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    dsimp [f]
    rw [sym j i]
    have hk := mul_le_mul_of_nonneg_left
      (pair_charge (u i) (u j) (y i) (y j)) (pos i j)
    linarith
  simp only [← Finset.sum_div, Finset.sum_add_distrib] at h
  rw [hswap] at h
  linarith

theorem complement (x q b n : ℝ) (tot : q = x^2)
    (split : q = b+n) (B : ℝ) (near : n ≤ B) : x^2-B ≤ b := by linarith

theorem charge_split (x a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (h : x ≤ a+b) : x^2 ≤ 2*a^2+2*b^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+b+x by linarith),
    sq_nonneg (a-b)]

theorem fast_residual (x w C B : ℝ)
    (lower : w^2 ≤ x^2) (upper : x^2 ≤ C+B) (small : B ≤ w^2/2) :
    w^2/2 ≤ C := by linarith

theorem sorted_ratio (l d l' d' k : ℝ) (a : l+k < l') (b : d'+k < d) :
    2*k < (l'-d')-(l-d) := by linarith

theorem cutoff_power (q : ℝ) (hq : 3 ≤ q) :
    1 - (12+9/q)/32 > 1/2 := by
  have a : 9/q ≤ 3 := (div_le_iff₀ (by linarith : 0 < q)).2 (by linarith)
  linarith

theorem scalar_obstruction (a b : ℝ) : (a+b)^2-(a-b)^2 = 4*a*b := by ring

theorem ambient_error (x y z c : ℝ) (h : x ≤ y+z) (g : y ≤ c) :
    x-c ≤ z := by linarith

theorem orbit_pair (x y z v t : ℝ) :
    (x+t*y)*(z-t*v) = x*z + t*(y*z-x*v)-t^2*y*v := by ring

theorem time_phase (x a b : ℝ) : x*a-x*b = x*(a-b) := by ring

theorem trace_charge (x y dx dy : ℝ) :
    (dx*y+x*dy)/2+(dy*x+y*dx)/2 = dx*y+x*dy := by ring

theorem opposite_delay (s u v : ℝ) :
    (-s-u-v+u, -s-u-v+v) = (-(s+v),-(s+u)) := by
  ext <;> ring

theorem flux_difference (f a b c : ℝ) :
    f*(a-b)+f*(b-c)=f*(a-c) := by ring

theorem convolution_boundary (m q c : ℝ) (h : m = q+c) :
    q = m-c := by linarith

theorem gain_commutator {R : Type*} [Ring R] (B P J : R) :
    (B*P - P*B - 1)*J = (B-1)*P*J + (P-1)*J - P*B*J := by
  noncomm_ring

theorem derivative_commutator {R : Type*} [Ring R] (U B A : R) :
    U*(B*A-A*B) = -(U*A*B)+U*B*A := by noncomm_ring

theorem one_step {R : Type*} [Ring R] (V W B U r : R) (h : V = W*U) :
    W*B*U-V*B = W*B*(U-r)+W*B*r-V*B := by
  rw [h]
  noncomm_ring

theorem end_filter (a b m : ℝ) :
    (a^2-b^2)/(4*m) = ((a-b)*(a+b))/(4*m) := by ring

theorem discrete_change (a b : ℝ) : 2*a*(b-a) = b^2-a^2-(b-a)^2 := by ring

theorem physical_positivity (c C J T : ℝ)
    (a : C/J ≤ c/4) (b : C/T ≤ c/4) : c/2 ≤ c-C/J-C/T := by linarith

end Joint82

#print axioms Joint82.pair_charge
#print axioms Joint82.dual_row
#print axioms Joint82.dual_choice
#print axioms Joint82.relation_bound
#print axioms Joint82.complement
#print axioms Joint82.charge_split
#print axioms Joint82.fast_residual
#print axioms Joint82.sorted_ratio
#print axioms Joint82.cutoff_power
#print axioms Joint82.scalar_obstruction
#print axioms Joint82.ambient_error
#print axioms Joint82.orbit_pair
#print axioms Joint82.time_phase
#print axioms Joint82.trace_charge
#print axioms Joint82.opposite_delay
#print axioms Joint82.flux_difference
#print axioms Joint82.convolution_boundary
#print axioms Joint82.gain_commutator
#print axioms Joint82.derivative_commutator
#print axioms Joint82.one_step
#print axioms Joint82.end_filter
#print axioms Joint82.discrete_change
#print axioms Joint82.physical_positivity
