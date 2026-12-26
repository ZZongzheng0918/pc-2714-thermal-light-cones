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

/- Finite algebra for the signed interval and prefix tests. -/
noncomputable section
namespace Orbit84
open Finset

theorem dual_quadratic (x v : ℝ) : v^2 = x^2 + 2*x*(v-x)+(v-x)^2 := by ring

theorem projection_gap (d m v e f : ℝ)
    (lo : d - 2*e + v ≤ m) (hi : m ≤ d+f) : v ≤ 2*e+f := by
  linarith

theorem trial_cost (d m v b e : ℝ)
    (lo : d - 2*e + v ≤ m) (hi : m ≤ b) :
    0 ≤ b-m ∧ b-m+v ≤ b-d+2*e := by
  constructor <;> linarith

theorem linear_certificate (a x g : ℝ) (h : g ≤ x*(a-x)) :
    x^2 + 2*g ≤ a^2 := by nlinarith [sq_nonneg (a-x)]

theorem step_quadratic (a d t : ℝ) :
    (a+t*d)^2 = a^2 + 2*t*(a*d) + t^2*d^2 := by ring

theorem discrete_cross (u v : ℝ) : 2*(u*v) ≤ u^2+v^2 := by
  nlinarith [sq_nonneg (u-v)]

theorem dyadic_charge {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    2 * (∑ i ∈ s, x i * y i) ≤
     (∑ i ∈ s, (x i)^2) + ∑ i ∈ s, (y i)^2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => discrete_cross (x i) (y i))

theorem common_interval (d e h v : ℝ) (pos : 0 < d)
    (lo : d^2 - d*e ≤ v) (up : v ≤ d*h) : d ≤ e + h := by
  by_contra! hh
  nlinarith [mul_pos pos (sub_pos.mpr hh)]

theorem pressure_clip (b L : ℝ) (b0 : 0 ≤ b) (h : 1 ≤ L) :
    min 1 (b/L) ≤ b := by
  have hh : b/L ≤ b := (div_le_iff₀ (by linarith : 0 < L)).mpr (by nlinarith)
  exact le_trans (min_le_right _ _) hh

theorem pressure_chain (a b c d : ℝ) : (a-b)+(b-c)+(c-d) = a-d := by ring

theorem energy_source (A B : ℝ) (u t : ℝ) (h : 0 < t)
    (hu : u ≤ A*t+B) : u/t ≤ A+B/t := by
  rw [div_le_iff₀ h, add_mul, div_mul_cancel₀ _ h.ne']
  exact hu

theorem compact_inverse {R : Type*} [Ring R] (Q D K : R)
    (h : K*(1-D)=1-Q) : K-K*D=1-Q := by
  rw [mul_sub, mul_one] at h
  exact h

theorem measure_jordan (a m M x y : ℝ) (ha : 0 ≤ a)
    (hm : m ≤ x) (hM : y ≤ M) :
    (1+a)*m-a*M ≤ (1+a)*x-a*y := by nlinarith

theorem commutator_fields {R : Type*} [Ring R] (A B P Q : R) :
    A*B*(P*Q)-P*Q*(A*B) =
    A*(B*P-P*B)*Q+A*P*(B*Q-Q*B)+(A*P-P*A)*Q*B+P*(A*Q-Q*A)*B := by
  noncomm_ring

theorem move_commutator {R : Type*} [Ring R] (P Q A : R) :
    A*P*Q = A*Q*P+A*(P*Q-Q*P) := by noncomm_ring

theorem jacobi_split {R : Type*} [Ring R] (H X Y : R) :
    H*(X*Y)-(X*Y)*H = (H*X-X*H)*Y+X*(H*Y-Y*H) := by noncomm_ring

theorem endpoint_polar (g u e : ℝ) (h : 1-g^2 ≤ u^2)
    (lo : -(1-u^2) ≤ e) : 1-2*g^2 ≤ u^2+e := by linarith

theorem polar_compare (g : ℝ) : 1-4*g^2 ≤ (1-2*g^2)^2 := by
  nlinarith [sq_nonneg (g^2)]

theorem endpoint_contradiction (p w c C : ℝ)
    (hp : 0 < p) (h : c*p*w^2 ≤ C/p) : c*(p*w)^2 ≤ C := by
  have k := (le_div_iff₀ hp).mp h
  nlinarith

end Orbit84

#print axioms Orbit84.dual_quadratic
#print axioms Orbit84.projection_gap
#print axioms Orbit84.trial_cost
#print axioms Orbit84.linear_certificate
#print axioms Orbit84.step_quadratic
#print axioms Orbit84.discrete_cross
#print axioms Orbit84.dyadic_charge
#print axioms Orbit84.common_interval
#print axioms Orbit84.pressure_clip
#print axioms Orbit84.pressure_chain
#print axioms Orbit84.energy_source
#print axioms Orbit84.compact_inverse
#print axioms Orbit84.measure_jordan
#print axioms Orbit84.commutator_fields
#print axioms Orbit84.move_commutator
#print axioms Orbit84.jacobi_split
#print axioms Orbit84.endpoint_polar
#print axioms Orbit84.polar_compare
#print axioms Orbit84.endpoint_contradiction
