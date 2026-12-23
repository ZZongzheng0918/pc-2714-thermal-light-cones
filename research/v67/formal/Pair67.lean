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

/- Auxiliary checks on the scalar steps in note 67. -/
noncomputable section
namespace Joint67

theorem imaginary_pair (z : ℂ) :
    (Complex.I*z-Complex.I*star z).re = -2*z.im := by
  simp
  ring

theorem cos_sin_difference (a b : ℂ) :
    ((a+Complex.I*b)*star (a+Complex.I*b)
      - (a-Complex.I*b)*star (a-Complex.I*b)).re =
      -4*(Complex.I*star b*a).re := by
  simp
  ring

theorem wedge_swap (a b c d : ℝ) :
    a*d-b*c = -(c*b-d*a) := by ring

theorem wedge_same (a b k : ℝ) : a*(k*b)-b*(k*a)=0 := by ring

theorem wedge_translate (a b c d e f : ℝ) :
    (a*(d+f)-b*(c+e))=(a*d-b*c)+(a*f-b*e) := by ring

theorem common_origin (x y u s : ℝ) :
    (s*y-u)-(s*x-u)=s*(y-x) := by ring

theorem ordered_symbol (x y c f g : ℝ) :
    c*(f*(y*g)-(x*f)*g)=c*(y-x)*f*g := by ring

theorem ordered_dominance (x y a c : ℝ)
    (h : 7/8 ≤ y-x) (hc : 0 ≤ c) (ha : a ≤ c*(7/8)) :
    0 ≤ c*(y-x)-a := by
  nlinarith [mul_le_mul_of_nonneg_left h hc]

theorem ordered_positive (x y f g c : ℝ) (h : x ≤ y)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hc : 0 ≤ c) :
    0 ≤ c*(y-x)*f*g := by
  exact mul_nonneg (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr h)) hf) hg

theorem separated (x y : ℝ) (hx : |x| ≤ 1/16) (hy : |y-1| ≤ 1/16) :
    7/8 ≤ y-x := by
  have a := abs_le.mp hx
  have b := abs_le.mp hy
  linarith

theorem two_scores (p q : ℝ) :
    p-|p+q| ≤ min (max p 0) (max (-q) 0) := by
  apply le_min
  · exact le_trans (sub_le_self _ (abs_nonneg _)) (le_max_left _ _)
  · apply le_trans _ (le_max_left _ _)
    linarith [le_abs_self (p+q)]

theorem accepted_opp (p q : ℝ) (hp : 0 < p) (h : |p+q| ≤ |p|/2) :
    q ≤ -p/2 := by
  rw [abs_of_pos hp] at h
  linarith [le_abs_self (p+q)]

theorem rejected_charge (p q : ℝ) (h : |p|/2 < |p+q|) :
    |p| ≤ 2*|p+q| := by linarith

theorem centered_scale (b l : ℝ) (hb : b ≠ 0) :
    (l/b^2)^2=(l/b^4)*l := by field_simp

theorem scale_count (b l : ℝ) (hb : b ≠ 0) (hl : l ≠ 0) :
    (l/b^5)/(l/b^4)=1/b := by field_simp

theorem ratio_degree (b l : ℝ) (hb : b ≠ 0) (hl : l ≠ 0) :
    (l/b)/(l/b^2)=b := by field_simp

theorem affine_derivative (r l x : ℝ) :
    ((l+r)/2)^2-(x-(r-l)/2)^2=(r-x)*(l+x) := by ring

theorem root_switch (x r z : ℝ) (h : r ≤ x) (hr : 0 < r) :
    (1-x/r)*z*z ≤ 0 := by
  rw [mul_assoc]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by simpa using h))) (mul_self_nonneg _)

theorem compensator (x j b l : ℝ) :
    -x*b+2*j*(x/l)=x*(2*j/l-b) := by ring

theorem compensator_negative (x y : ℝ) (hx : x ≤ 0) (hy : 0 ≤ y) :
    x*y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx hy

theorem compensator_positive (x y l : ℝ) (hx : x ≤ l) (hy : 0 ≤ y)
    (h : l*y ≤ 2) : x*y ≤ 2 :=
  le_trans (mul_le_mul_of_nonneg_right hx hy) h

theorem prescribed_sign (a e f : ℝ) (ha : a*e*f ≥ 0) :
    a*(e*f) ≥ 0 := by rw [← mul_assoc]; exact ha

theorem noisy_charge (a b z p q : ℝ)
    (h : a+b=z) (hb : -q ≤ b) (hz : |z| ≤ p) : a ≤ p+q := by
  linarith [le_abs_self z]

theorem net_min (p q r d : ℝ)
    (hp : d ≤ p) (hq : d ≤ q) (hr : d ≤ r) :
    d ≤ min (min p q) r := le_min (le_min hp hq) hr

theorem clipped_loss (l x b v k : ℝ) (hl : 0 < l) (hk : 0 < k)
    (hb : 0 ≤ b) (h₁ : l^2 ≤ x*b) (h₂ : k*x ≤ v*l) :
    k*l ≤ v*b := by
  apply le_of_mul_le_mul_right _ hl
  have h₃ := mul_le_mul_of_nonneg_left h₁ (le_of_lt hk)
  have h₄ := mul_le_mul_of_nonneg_right h₂ hb
  nlinarith

theorem event_weight (v c x p n : ℝ) (hv : 0 ≤ v) (h₁ : c*v ≤ x)
    (h₂ : x*v ≤ p*n) : c*v^2 ≤ p*n := by
  nlinarith [mul_le_mul_of_nonneg_right h₁ hv]

theorem equal_widths (x n : ℝ) (hn : n ≠ 0) : n*(x/n)=x := by field_simp

theorem receiver_budget (x n : ℝ) (hn : n ≠ 0) :
    n*(x/n)^2=x^2/n := by field_simp

theorem translate_weight (x : ℝ) : 1+(x+1)^2 ≤ 3*(1+x^2) := by
  nlinarith [sq_nonneg (x-1)]

end Joint67
#print axioms Joint67.imaginary_pair
#print axioms Joint67.cos_sin_difference
#print axioms Joint67.wedge_swap
#print axioms Joint67.wedge_same
#print axioms Joint67.wedge_translate
#print axioms Joint67.common_origin
#print axioms Joint67.ordered_symbol
#print axioms Joint67.ordered_dominance
#print axioms Joint67.ordered_positive
#print axioms Joint67.separated
#print axioms Joint67.two_scores
#print axioms Joint67.accepted_opp
#print axioms Joint67.rejected_charge
#print axioms Joint67.centered_scale
#print axioms Joint67.scale_count
#print axioms Joint67.ratio_degree
#print axioms Joint67.affine_derivative
#print axioms Joint67.root_switch
#print axioms Joint67.compensator
#print axioms Joint67.compensator_negative
#print axioms Joint67.compensator_positive
#print axioms Joint67.prescribed_sign
#print axioms Joint67.noisy_charge
#print axioms Joint67.net_min
#print axioms Joint67.clipped_loss
#print axioms Joint67.event_weight
#print axioms Joint67.equal_widths
#print axioms Joint67.receiver_budget
#print axioms Joint67.translate_weight
