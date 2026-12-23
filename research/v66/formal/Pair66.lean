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

/- Auxiliary identities for Signed thermal currents at a common receiver.
   The analytical bounds and the registered theorem are outside this file. -/
noncomputable section
namespace Joint66
section Algebra
variable {A : Type*} [Ring A]

theorem double_commutator (y x : A) (h : y*y=1) :
    y*(y*x-x*y)-(y*x-x*y)*y=2*x-2*(y*x*y) := by
  calc
    _ = y*y*x - 2*(y*x*y)+x*(y*y) := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem product_commutator (k a b : A) :
    k*(a*b)-a*b*k=(k*a-a*k)*b+a*(k*b-b*k) := by noncomm_ring

theorem peel_commutator (a b d : A) :
    a*(b*d-d*b)-(b*d-d*b)*a =
      (a*b-b*a)*d-d*(a*b-b*a)+b*(a*d-d*a)-(a*d-d*a)*b := by noncomm_ring

theorem array_transfer (ta t d : A) :
    ta*t-d=(ta-d)*t+d*(t-d)+(d*d-d) := by noncomm_ring

theorem two_children (p x y : A) (h : p*p=p) :
    x*p*p*y+x*(1-p)*(1-p)*y=x*y := by
  calc
    _ = x*(p*p+(1-p)*(1-p))*y := by noncomm_ring
    _ = x*(1-2*p+2*(p*p))*y := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem left_edge (a l b : A) :
    (b-1)*(a-l)= -(1-b)*a+(1-b)*l := by noncomm_ring

theorem right_edge (a l b : A) :
    b*(a-l)=b*(1-l)-b*(1-a) := by noncomm_ring

theorem insert_projection (a d x : A) :
    a*d*x-d*x=(a-1)*d*x := by noncomm_ring

theorem form_shift (a b x y : A) :
    a*x-b*y=(a-b)*x+b*(x-y) := by noncomm_ring

theorem push_rotation (v u w x : A) :
    v*(u*x-x*u)*w=v*u*x*w-v*x*u*w := by noncomm_ring

theorem shifted_integrand (a b c d : A) :
    (a-b)-(c-d)=(a-c)-(b-d) := by noncomm_ring

end Algebra

theorem restore_z (h y x z : ℝ) (hh : h ≠ 0) (hy : y = -2*h*z+2*x) :
    -(y-8*x/4)/(2*h)=z := by rw [hy]; field_simp; ring

theorem squared_error (a b : ℝ) :
    (a-b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a+b)]

theorem prefix_cost (a b : ℝ) :
    (a-b)^2-a^2 = b^2-2*a*b := by ring

theorem terminal_cost (a b : ℝ) :
    a^2-b^2=(a-b)*(a+b) := by ring

theorem pulse_weight (t u l : ℝ) : l-(t+u)=(l-u)-t := by ring

theorem shifted_energy (a b c : ℝ) :
    (a-b)+(b-c) = a-c := by ring

theorem odd_integral (p q s : ℝ) (h : p+q=s) :
    s-p=q := by linarith

theorem scalar_channel (ar ai br bi : ℝ) :
    -(br*ai-bi*ar)=bi*ar-br*ai := by ring

theorem same_phase (a b c : ℝ) : (c*b)*a-(c*a)*b=0 := by ring

theorem primitive_product (x₁ x₂ y₁ y₂ : ℝ) :
    (x₂-x₁)*(y₂-y₁)=x₂*y₂+x₁*y₁-x₂*y₁-x₁*y₂ := by ring

theorem sym_integral (x y : ℝ) : (x+y)/2+(y+x)/2=x+y := by ring

theorem paired_lower (p d : ℝ) :
    p-|p+d| ≤ min (max p 0) (max (-d) 0) := by
  apply le_min
  · exact le_trans (sub_le_self _ (abs_nonneg _)) (le_max_left _ _)
  · apply le_trans _ (le_max_left _ _)
    linarith [le_abs_self (p+d)]

theorem triple_match (t w p n s : ℝ) (hp : t-w ≤ p)
    (hn : t-w ≤ n) (hs : t-w ≤ s) :
    t-w ≤ min (min p n) s := le_min (le_min hp hn) hs

theorem receiver_pair (s a b e₁ e₂ : ℝ)
    (h : s ≤ a+b) (hx : a ≤ e₁) (hy : b ≤ e₂) :
    s ≤ e₁+e₂ := by linarith

theorem clip_cost (p x b v k : ℝ) (hp : 0 < p) (_hv : 0 < v) (hk : 0 < k)
    (hx : 0 ≤ b) (h₁ : p^2 ≤ x*b) (h₂ : k*x ≤ v*p) :
    k*p ≤ v*b := by
  apply le_of_mul_le_mul_right _ hp
  have h₃ := mul_le_mul_of_nonneg_left h₁ (le_of_lt hk)
  have h₄ := mul_le_mul_of_nonneg_right h₂ hx
  nlinarith

theorem block_length (n v k : ℝ) (hv : v ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) :
    n/(k*n/v)=v/k := by field_simp

theorem event_mass (a p c n v : ℝ) (h₁ : c*v ≤ a)
    (h₂ : a*v ≤ n*p) (hv : 0 ≤ v) : c*v^2 ≤ n*p := by
  nlinarith [mul_le_mul_of_nonneg_right h₁ hv]

theorem count_widths (w b p a : ℝ) (hs : a ≤ b*w)
    (ha : p ≤ a) : p ≤ b*w := le_trans ha hs

theorem matched_after_errors (v q s e d : ℝ) (h₁ : v-e ≤ s)
    (h₂ : s-d ≤ q) : v-e-d ≤ q := by linarith

theorem tilted_cost (a b e : ℝ) (hb : 0 ≤ b) (he : 0 ≤ e)
    (h : a^2 ≤ a*b+e^2) : a ≤ b+e := by
  by_contra! q
  have hp : e*(a-e) ≥ 0 := mul_nonneg he (by linarith)
  have hh : 0 < a*(a-b-e) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem band_error (x y z r : ℝ) (h₁ : |x-z| ≤ y) (h₂ : 0 ≤ z)
    (hr : z ≤ r) : -y ≤ x ∧ x ≤ y+r := by
  have h := abs_le.mp h₁
  constructor <;> linarith

theorem low_scale (n : ℝ) (hn : n ≠ 0) :
    n*(1/n)=1 := by field_simp

theorem wedge_width (x y w b : ℝ) (h₁ : |x-w| ≤ b) (h₂ : |y-w| ≤ b) :
    |x-y| ≤ 2*b := by
  have g := abs_le.mp h₁
  have h := abs_le.mp h₂
  apply abs_le.mpr
  constructor <;> linarith

theorem positive_side (x w b : ℝ) (hw : b < w) (h : |x-w| ≤ b) : 0 < x := by
  have a := abs_le.mp h
  linarith

theorem negative_side (x w b : ℝ) (hw : w < -b) (h : |x-w| ≤ b) : x < 0 := by
  have a := abs_le.mp h
  linarith

theorem twin_gap (a b x e : ℝ) (ha : |a-x| ≤ e) (hb : |b-x-1| ≤ e) :
    1-2*e ≤ b-a ∧ b-a ≤ 1+2*e := by
  have h₁ := abs_le.mp ha
  have h₂ := abs_le.mp hb
  constructor <;> linarith

theorem signed_imaginary (a b : ℂ) (h : b=star a) :
    (Complex.I*a-Complex.I*b).re = -2*a.im := by
  rw [h]
  simp
  ring

theorem two_form_lower (x y : ℝ) : x-|x-y| ≤ min x y := by
  apply le_min
  · exact sub_le_self _ (abs_nonneg _)
  · linarith [le_abs_self (x-y)]

theorem scale_mode (d u t : ℝ) :
    (t/(u/|d|))^2 = (t*d/u)^2 := by
  rw [div_div_eq_mul_div, div_pow, mul_pow, sq_abs]
  ring

end Joint66

#print axioms Joint66.double_commutator
#print axioms Joint66.product_commutator
#print axioms Joint66.peel_commutator
#print axioms Joint66.array_transfer
#print axioms Joint66.two_children
#print axioms Joint66.left_edge
#print axioms Joint66.right_edge
#print axioms Joint66.insert_projection
#print axioms Joint66.form_shift
#print axioms Joint66.push_rotation
#print axioms Joint66.shifted_integrand
#print axioms Joint66.restore_z
#print axioms Joint66.squared_error
#print axioms Joint66.prefix_cost
#print axioms Joint66.terminal_cost
#print axioms Joint66.pulse_weight
#print axioms Joint66.shifted_energy
#print axioms Joint66.odd_integral
#print axioms Joint66.scalar_channel
#print axioms Joint66.same_phase
#print axioms Joint66.primitive_product
#print axioms Joint66.sym_integral
#print axioms Joint66.paired_lower
#print axioms Joint66.triple_match
#print axioms Joint66.receiver_pair
#print axioms Joint66.clip_cost
#print axioms Joint66.block_length
#print axioms Joint66.event_mass
#print axioms Joint66.count_widths
#print axioms Joint66.matched_after_errors
#print axioms Joint66.tilted_cost
#print axioms Joint66.band_error
#print axioms Joint66.low_scale
#print axioms Joint66.wedge_width
#print axioms Joint66.positive_side
#print axioms Joint66.negative_side
#print axioms Joint66.twin_gap
#print axioms Joint66.signed_imaginary
#print axioms Joint66.two_form_lower
#print axioms Joint66.scale_mode
