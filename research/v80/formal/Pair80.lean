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

/- Auxiliary calculations. This file does not formalize the spin system. -/
noncomputable section
namespace Joint80
open Finset

theorem separation (a b u v K D : ℝ) (h : 2*K+D < b-a)
    (hl : u ≤ a+K) (hr : b-K ≤ v) : D < v-u := by linarith

theorem phase_shift (s a b t : ℝ) :
    (s+t)*b - (s+t)*a = s*(b-a)+t*(b-a) := by ring

theorem ramp_gain (a b c d : ℝ) :
    (b-a) - (d-c) = (c-a)-(d-b) := by ring

theorem interior_packet (w p r δ : ℝ) (hp : 0 < p)
    (hr : δ*w^2 ≤ r) : δ*(w*p)^2 ≤ r*p^2 := by
  calc
    δ*(w*p)^2 = δ*w^2*p^2 := by ring
    _ ≤ r*p^2 := mul_le_mul_of_nonneg_right hr (by positivity)

theorem scalar_lower (a b c : ℝ) (ha : 0 < a) (h : b^2 ≤ a*c) :
    b^2/a ≤ c := by
  apply (div_le_iff₀ ha).2
  nlinarith

theorem scalar_hit (a b : ℝ) (ha : 0 < a) :
    a*(b/a)=b ∧ a*(b/a)^2=b^2/a := by
  constructor <;> field_simp

theorem zero_receiver (b c : ℝ) (h : b^2 ≤ 0*c) : b=0 := by
  nlinarith [sq_nonneg b]

theorem strip_loss (x y z : ℝ) (h : x ≤ y+z) (hx : 0 ≤ x) :
    x^2 ≤ 2*y^2+2*z^2 := by
  nlinarith [sq_nonneg (y-z),mul_self_le_mul_self hx h]

theorem midpoint_ratio (x d y : ℝ) (hx : 2*x ≤ d) (hy : d+x ≤ y) :
    3*x ≤ y := by linarith

theorem signed_slots (u v a b : ℝ) :
    (u-v)*(a-b)=u*a+v*b-u*b-v*a := by ring

theorem mixed_difference (a b c d : ℝ) (h : b-a ≤ d-c) :
    0 ≤ a-b-c+d := by linarith

theorem abel_corner (a b c d x y u v : ℝ) :
    (a-b-c+d)*x*u + (b-d)*(x+y)*u + (c-d)*x*(u+v)
      + d*(x+y)*(u+v) = a*x*u+b*y*u+c*x*v+d*y*v := by ring

theorem sum_exchange {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (f : ι → κ → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    (∑ i ∈ s, a i * ∑ j ∈ t, f i j * b j) =
    ∑ j ∈ t, (∑ i ∈ s, a i * f i j) * b j := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem positive_weight (a b s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s*a+t*b)^2 ≤ (s+t)*(s*a^2+t*b^2) := by
  nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a-b))]

theorem probability_tail (a p : ℝ) (ha : a ≤ p+a/2) : a/2 ≤ p := by
  linarith

theorem remove_bad (g e a b : ℝ) (h : g ≤ e+a+b) (ha : a ≤ g/4)
    (hb : b ≤ g/4) : g/2 ≤ e := by linarith

theorem norm_control (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem transfer_reduction {R : Type} [Ring R] (b g : R)
    (h : b*g=g*b) : (b+g)*(b-g)=b*b-g*g := by
  rw [add_mul,mul_sub,mul_sub,h]
  noncomm_ring

theorem field_difference (a b h : ℝ) :
    (2*h*(a+b))^2-(4*h^2+a*b)^2= -(a^2-4*h^2)*(b^2-4*h^2) := by ring

theorem opposite_pair (a b x : ℝ) :
    a*x+b*(-x)+b*(-x)+a*x=2*(a-b)*x := by ring

theorem dual_test (a b c d : ℝ) (hd : 0 < d) (ha : 0 ≤ a-b)
    (h : a-b ≤ c) : (a-b)^2/d ≤ c^2/d := by
  exact div_le_div_of_nonneg_right (by nlinarith [mul_self_le_mul_self ha h]) hd.le

theorem threshold_conflict (p w a b c : ℝ) (hp : 0 < p) (ha : 0 < a)
    (hl : a*w^2/p ≤ b) (hu : b ≤ c/p) : w^2 ≤ c/a := by
  have h := (div_le_div_iff_of_pos_right hp).1 (le_trans hl hu)
  apply (le_div_iff₀ ha).2
  nlinarith

end Joint80

#print axioms Joint80.separation
#print axioms Joint80.phase_shift
#print axioms Joint80.ramp_gain
#print axioms Joint80.interior_packet
#print axioms Joint80.scalar_lower
#print axioms Joint80.scalar_hit
#print axioms Joint80.zero_receiver
#print axioms Joint80.strip_loss
#print axioms Joint80.midpoint_ratio
#print axioms Joint80.signed_slots
#print axioms Joint80.mixed_difference
#print axioms Joint80.abel_corner
#print axioms Joint80.sum_exchange
#print axioms Joint80.positive_weight
#print axioms Joint80.probability_tail
#print axioms Joint80.remove_bad
#print axioms Joint80.norm_control
#print axioms Joint80.transfer_reduction
#print axioms Joint80.field_difference
#print axioms Joint80.opposite_pair
#print axioms Joint80.dual_test
#print axioms Joint80.threshold_conflict
