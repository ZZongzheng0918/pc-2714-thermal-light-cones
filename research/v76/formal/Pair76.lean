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

/- Auxiliary identities for the packet, thermal and string estimates.
   The analytic estimates and spin dynamics are in the paper. -/
noncomputable section
namespace Joint76
open Finset

theorem scaled (R S p : ℝ) (h : 0 < S) :
    p*(R/S)*S=p*R := by field_simp

theorem energy_scale (w p : ℝ) (h : 0 < p) :
    (p*w)^2/p=p*w^2 := by field_simp

theorem amplification (w p : ℝ) (h : p ≤ 1) (hp : 0 ≤ p) :
    (p*w)^2 ≤ p*w^2 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg w)

theorem halfmass (x y p : ℝ) (hx : x ≤ p/8) (hy : p/2 ≤ y) :
    3*p/8 ≤ y-x := by linarith

theorem gain_tel (x y z : ℝ) :
    (z-y)+(y-x)=z-x := by ring

theorem derivatives (a b c d : ℝ) :
    (a+c)*(b+d)-(a*b+c*d)=a*d+c*b := by ring

theorem drop (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by nlinarith [sq_nonneg (a-b)]

theorem mixed (a b r : ℝ) (hr : 0 < r) :
    2*a*b ≤ r*a^2+b^2/r := by
  field_simp
  nlinarith [sq_nonneg (r*a-b)]

theorem signed_sum (x y : ℝ) :
    ((x+y)^2+(x-y)^2)/2=x^2+y^2 := by ring

theorem pulse_cost (a b p c : ℝ) (hp : 0 < p) (h : p*b ≤ c*a) :
    b ≤ c*a/p := by
  rw [le_div_iff₀ hp, mul_comm]
  exact h

theorem exception_fraction (e m w : ℝ) (h : 0 < w) (h1 : e*w ≤ m) :
    e ≤ m/w := by exact (le_div_iff₀ h).2 h1

theorem lower_again (a b c : ℝ) (h : b ≤ a/2) (g : a-b ≤ c) :
    a/2 ≤ c := by linarith

theorem selected_sum {ι : Type} (s : Finset ι) (f g : ι → ℝ) (c : ℝ)
    (h : ∀ i ∈ s, c*g i ≤ f i) :
    c*(∑ i ∈ s, g i) ≤ ∑ i ∈ s, f i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

theorem diagonal_deficit (a b g e : ℝ) (h : a ≤ g) (he : -e ≤ b-g) :
    a-b ≤ e := by linarith

theorem trace_cost (p m c : ℝ) (hp : 0 < p) (h : m ≤ c*p) :
    m/p ≤ c := by exact (div_le_iff₀ hp).2 h

theorem deleted (a d b : ℝ) (h : d*b ≤ a/2) :
    a/2 ≤ a-d*b := by linarith

theorem rayleigh (x y d : ℝ) (h : y ≤ d/2) (g : x ≥ d-y) :
    x ≥ d/2 := by linarith

theorem rate_square (x y : ℝ) :
    (x+y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x-y)]

theorem centered (x y p : ℝ) :
    (1-p)*x+p*y-x=p*(y-x) := by ring

theorem variance (a b k z : ℝ)
    (ha : a ≤ z) (hb : b ≤ z) :
    a+b+2*(1-k)*z ≤ (4-2*k)*z := by linarith

theorem mixing_base (k : ℝ) (h : 0 < k) :
    4-2*k < 4 := by linarith

theorem few_bad (m x l : ℝ) (hl : 0 ≤ l) (hu : l ≤ 1)
    (hx : x ≤ l*m/8) (hm : 8 ≤ l*m) :
    0 < (m-x)*l/2-x-1 := by
  nlinarith [mul_le_mul_of_nonneg_left hx hl, mul_le_mul_of_nonneg_right hu (show 0 ≤ l*m by linarith)]

theorem thermal_sign (x y : ℝ) (hx : 0 < x) (h : y = -x) : y < 0 := by linarith

theorem filter_exponent (d a b c : ℝ) (hd : 0 ≤ d) (h : a+b ≤ c/2) :
    -c*d+a*d+b*d ≤ -c*d/2 := by
  nlinarith [mul_le_mul_of_nonneg_right h hd]

theorem delay_budget (u d : ℝ) (h : 0 < d) :
    (1+u)^2/d ≤ (2+2*u^2)/d := by
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (1-u)]) h.le

theorem change_edges (a b c d : ℝ) :
    (a-b)-(c-d)=(a-c)-(b-d) := by ring

theorem shell_cost (h d : ℝ) (hh : 0 < h) (hd : 0 < d) :
    (1/h)^2*(h/d)=1/(h*d) := by field_simp

theorem radial (x r t : ℝ) (h : t ≤ r) (g : r ≤ x) :
    (r-t)^2 ≤ (x-t)^2 := by nlinarith

theorem case_split (a b c : ℝ) (h : c ≤ a+b) (hc : 0 ≤ c) :
    c^2 ≤ 2*a^2+2*b^2 := by
  nlinarith [rate_square a b]

theorem clip_bound (a b q : ℝ) (h : a ≤ b*q) (hb : 0 ≤ b) (hq : q ≤ 1) :
    a ≤ b := by nlinarith

theorem reflect (x y : ℝ) : x-2*((x-y)/2)=y := by ring

theorem opposite_phase (a b : ℂ) :
    (a+b)*(a-b)=a^2-b^2 := by ring

theorem tail_high (B x c : ℝ) (hb : 0 < B) (h : B^2*x ≤ c) :
    x ≤ c/B^2 := by
  rw [le_div_iff₀ (by positivity : 0 < B^2), mul_comm]
  exact h

section
variable {A : Type} [Ring A]

theorem telescope (S T Y U V : A) :
    S*Y*U-T*Y*V = S*Y*(U-V)+(S-T)*Y*V := by noncomm_ring

theorem swap_left (O S Y : A) :
    O*S*Y=S*O*Y+(O*S-S*O)*Y := by noncomm_ring

theorem string_pair (x y : A) (h : x*y+y*x=0) :
    (x+y)*(x+y)=x*x+y*y := by
  calc
    _ = x*x+(x*y+y*x)+y*y := by noncomm_ring
    _ = _ := by rw [h, add_zero]

theorem source_term (H X Y : A) :
    H*(X+Y)-(X+Y)*H=(H*X-X*H)+(H*Y-Y*H) := by noncomm_ring

theorem commutator_gap (D V Y : A) :
    D*V*Y=V*D*Y+(D*V-V*D)*Y := by noncomm_ring

theorem smooth_assembly (P D Y A0 : A) :
    D*Y-P*A0=(1-P)*D*Y+P*(D*Y-A0) := by noncomm_ring

theorem left_right (F M A0 : A) (h : M*A0*M=0) :
    F*M*A0*M*F=0 := by
  calc
    _ = F*(M*A0*M)*F := by noncomm_ring
    _ = _ := by rw [h,mul_zero,zero_mul]

theorem off_diagonal (M X : A) (h : M*X*M=0) :
    X=(1-M)*X+M*X*(1-M) := by
  calc
    _ = X-M*X*M := by rw [h,sub_zero]
    _ = _ := by noncomm_ring

end
end Joint76
end
#print axioms Joint76.scaled
#print axioms Joint76.energy_scale
#print axioms Joint76.amplification
#print axioms Joint76.halfmass
#print axioms Joint76.gain_tel
#print axioms Joint76.derivatives
#print axioms Joint76.drop
#print axioms Joint76.mixed
#print axioms Joint76.signed_sum
#print axioms Joint76.pulse_cost
#print axioms Joint76.exception_fraction
#print axioms Joint76.lower_again
#print axioms Joint76.selected_sum
#print axioms Joint76.diagonal_deficit
#print axioms Joint76.trace_cost
#print axioms Joint76.deleted
#print axioms Joint76.rayleigh
#print axioms Joint76.rate_square
#print axioms Joint76.centered
#print axioms Joint76.variance
#print axioms Joint76.mixing_base
#print axioms Joint76.few_bad
#print axioms Joint76.thermal_sign
#print axioms Joint76.filter_exponent
#print axioms Joint76.delay_budget
#print axioms Joint76.change_edges
#print axioms Joint76.shell_cost
#print axioms Joint76.radial
#print axioms Joint76.case_split
#print axioms Joint76.clip_bound
#print axioms Joint76.reflect
#print axioms Joint76.opposite_phase
#print axioms Joint76.tail_high
#print axioms Joint76.telescope
#print axioms Joint76.swap_left
#print axioms Joint76.string_pair
#print axioms Joint76.source_term
#print axioms Joint76.commutator_gap
#print axioms Joint76.smooth_assembly
#print axioms Joint76.left_right
#print axioms Joint76.off_diagonal
