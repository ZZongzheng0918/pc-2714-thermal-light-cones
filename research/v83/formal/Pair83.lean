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

/- Auxiliary lemmas for the lagged response, independent of spin inputs. -/
noncomputable section
namespace Orbit83
open Finset

theorem pair_charge (u v y z : ℝ) :
    2 * (u*y)*(v*z) ≤ u^2*z^2 + v^2*y^2 := by
  nlinarith [sq_nonneg (u*z-v*y)]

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


theorem motion_identity (a b f : ℝ) :
    2*(a-f)*(b-a) = (b-f)^2-(a-f)^2-(b-a)^2 := by ring

theorem motion_sum (n : ℕ) (u : ℕ → ℝ) :
    (∑ k ∈ range n, 2*(u k-u 0)*(u (k+1)-u k)) =
      (u n-u 0)^2 - ∑ k ∈ range n, (u (k+1)-u k)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, motion_identity]
    ring

theorem closing (z a b : ℝ) (h : z^2 ≤ a*z+b^2) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : z ≤ a+b := by
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < z+b by linarith),mul_nonneg ha hb]

theorem gain_commutator {R : Type*} [Ring R] (B P J : R) :
    (B*P-P*B-1)*J = (B-1)*P*J+(P-1)*J-P*B*J := by noncomm_ring

theorem translated_primitive {R : Type*} [Ring R] (W U F : R) (h : W*U = 1) :
    W*(F*U-U*F)=W*F*U-F := by
  rw [mul_sub, ← mul_assoc W F, ← mul_assoc W U, h, one_mul]

theorem averaged_delay (x y z r : ℝ) :
    x*y-z*r = (x-z)*y+z*(y-r) := by ring

theorem plateau (a b w : ℝ) (h : a ≥ 2*w) (e : |a-b| ≤ w) :
    b ≥ w := by linarith [(abs_le.mp e).2]

theorem separated_slab (a b c : ℝ) (hb : b ≤ 2*a)
    (hc : c ≤ 3*b/16) : a-c ≥ 5*a/8 := by linarith

theorem two_sided_product (x y u v : ℝ) :
    2*(x*u)*(y*v) ≤ (x*v)^2+(y*u)^2 := by
  nlinarith [sq_nonneg (x*v-y*u)]

theorem remaining_pairs (a near far cost : ℝ)
    (h : a=near+far) (h1 : near ≤ cost) (h2 : 2*cost ≤ a) :
    a/2 ≤ far := by linarith

theorem normalized_target (p w C : ℝ) (hp : 0 < p)
    (h : p*w^2 ≤ C/p) : (p*w)^2 ≤ C := by
  have h' := (le_div_iff₀ hp).mp h
  nlinarith

theorem positive_penalty (x y d p : ℝ)
    (hh : 2*x = y+d^2-2*p*d) : 2*x ≥ y+d^2/2-2*p^2 := by
  nlinarith [sq_nonneg (d-2*p)]

theorem early_cut {R : Type*} [Ring R] (P Q Z : R)
    (h : P=1-Q) (idq : Q*Q=Q) (idz : Z*Z=Z) :
    P*(Z-Q)+(Z-Q)*P=(Z-Q)+(Z-Q)*(Z-Q) := by
  rw [h]
  noncomm_ring [idq, idz]

theorem signal_phase (x y p q : ℝ) :
    (x*p+y*q)^2+(x*q-y*p)^2=(x^2+y^2)*(p^2+q^2) := by ring

theorem signed_difference (a b c d : ℝ) :
    (a+b)*(c+d)-(a-b)*(c-d)=2*(a*d+b*c) := by ring

theorem remote_example (n r e : ℝ) (h : n*r^2 = 1) :
    (n*r)^2-e*(n*r^2)=n-e := by
  have f := congrArg (fun x : ℝ => n*x) h
  rw [h]
  nlinarith

end Orbit83

#print axioms Orbit83.pair_charge
#print axioms Orbit83.relation_bound
#print axioms Orbit83.motion_identity
#print axioms Orbit83.motion_sum
#print axioms Orbit83.closing
#print axioms Orbit83.gain_commutator
#print axioms Orbit83.translated_primitive
#print axioms Orbit83.averaged_delay
#print axioms Orbit83.plateau
#print axioms Orbit83.separated_slab
#print axioms Orbit83.two_sided_product
#print axioms Orbit83.remaining_pairs
#print axioms Orbit83.normalized_target
#print axioms Orbit83.positive_penalty
#print axioms Orbit83.early_cut
#print axioms Orbit83.signal_phase
#print axioms Orbit83.signed_difference
#print axioms Orbit83.remote_example
