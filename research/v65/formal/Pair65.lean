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

/- Auxiliary calculations for Predicting thermal cut positions.
   The Gibbs estimates and the registered propagation statement are not formalized. -/
noncomputable section
namespace Joint65

section Algebra
variable {A : Type*} [Ring A]

theorem left_defect (l i a : A) :
    i*(a-l)-(i-l) = -i*(1-a)+(1-i)*l := by noncomm_ring

theorem right_defect (l i a : A) :
    (1-i)*(a-l)-(a-i) = i*(1-a)-(1-i)*l := by noncomm_ring

theorem triangular_remainder (a l n : A) :
    a*n*(a-l) - (a*(1-l)*n-a*n*(1-a)+a*l*n*(1-l)) =
      -a*((1-l)*n*l) := by noncomm_ring

theorem triangular (a l n : A) (h : (1-l)*n*l=0) :
    a*n*(a-l) = a*(1-l)*n-a*n*(1-a)+a*l*n*(1-l) := by
  apply sub_eq_zero.mp
  rw [triangular_remainder, h, mul_zero]

theorem restore_multiplier (a l n m : A) :
    a*m*(a-l) = a*n*(a-l)+a*(m-n)*(a-l) := by noncomm_ring

theorem opposite_block (a l m : A) (h : a*a=a) :
    (1-a)*m*(a-l) = (m*a-a*m)*(a-l)-m*(1-a)*l := by
  have g : (1-a)*(a-l)=-(1-a)*l := by
    rw [mul_sub, sub_mul, one_mul, h, sub_self, zero_sub, neg_mul]
  calc
    _ = (m*a-a*m)*(a-l)+m*((1-a)*(a-l)) := by noncomm_ring
    _ = _ := by rw [g]; noncomm_ring

theorem right_shell (p q : A) (h : p*p=p) :
    q-p = (1-p)*(q-p)-p*(1-q) := by
  rw [sub_mul, mul_sub p q p, h]
  noncomm_ring

theorem telescope_edges (a b c : A) : (b-a)+(c-b)+(1-c)=1-a := by noncomm_ring

theorem derivative_split (d p x : A) :
    d*(p*x) = p*(d*x)+(d*p-p*d)*x := by noncomm_ring

theorem derivative_other (d p x : A) :
    d*((1-p)*x) = (1-p)*(d*x)-(d*p-p*d)*x := by noncomm_ring

theorem derivative_product (d x y : A) :
    d*(x*y)-(x*y)*d = (d*x-x*d)*y+x*(d*y-y*d) := by noncomm_ring

theorem derivative_inverse (d x y : A) (h : x*y=1) (g : y*x=1) :
    d*y-y*d = -y*(d*x-x*d)*y := by
  calc
    _ = y*x*d*y - y*d*(x*y) := by rw [g, h, one_mul, mul_one]
    _ = _ := by noncomm_ring

theorem difference_time (u a b : A) :
    u*(a-b)-(a-b)*u=(u*a-a*u)-(u*b-b*u) := by noncomm_ring

theorem shell_commute (k x y w : A) :
    k*x*y-w*x*k = (k*x-x*k)*y+x*k*(y-w)+(x*k*w-w*x*k) := by noncomm_ring

end Algebra

theorem carry_budget (remaining guess : ℝ) :
    remaining*guess+remaining*(1-guess)=remaining := by ring

theorem positive_remainder (r h : ℝ) (hr : 0 ≤ r) (hh : h ≤ 1) :
    0 ≤ r*(1-h) := mul_nonneg hr (sub_nonneg.mpr hh)

theorem block_budget (w f : ℝ) (hf : 0<f) : (w/f)*f=w :=
  div_mul_cancel₀ w (ne_of_gt hf)

theorem sum_squares (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  nlinarith [sq_nonneg (x-y)]

theorem tail_lost (x y a : ℝ) (h : y^2 ≤ a) :
    (x+y)^2 ≤ 2*(x^2+a) := by nlinarith [sum_squares x y]

theorem two_flip_phase (x y a b : ℝ) :
    x*y-a*b = a*(y-b)+b*(x-a)+(x-a)*(y-b) := by ring

theorem deleted_site (za zb w r : ℝ) (hb : zb ≠ 0) (h : za=zb+w*zb+r) :
    za/zb=1+w+r/zb := by rw [h]; field_simp

theorem ratio_bounds (x a e : ℝ) (ha : a ≤ 1/3) (_he : 0 ≤ e)
    (he' : e ≤ a/2) (h : |x-(1-a)| ≤ e) :
    1/2 ≤ x ∧ x ≤ 1-a/2 := by
  have hg := abs_le.mp h
  constructor <;> linarith

theorem ratio_floor (x y : ℝ) (h : 1/2 ≤ x) (k : 0 ≤ y) (t : x*y=1) :
    y ≤ 2 := by nlinarith

theorem binary_mass (a b : ℝ) (h : 0 ≤ a) (g : b ≤ 1) : a*b ≤ a :=
  mul_le_of_le_one_right h g

theorem integral_split (p v r : ℝ) (h : v=p+r) :
    p^2 ≤ 2*(v^2+r^2) := by rw [h]; nlinarith [sq_nonneg (p+2*r)]

theorem exponent_checks : (1:ℝ)/2-2/3 < 0 ∧
    (1:ℝ)/8-1/3 < 0 ∧ (1:ℝ)/3-1/2 < 0 ∧
    ((1:ℝ)-5/4)*3 = -3/4 ∧ ((17:ℝ)/20)*(5/4)>1 := by norm_num

theorem count_survivors (p b m v good bad : ℝ) (h : v ≤ good+bad)
    (hg : good ≤ b*p*m) (hb : bad ≤ v/2) :
    v/2 ≤ b*p*m := by linarith

theorem union_exclusion (total hit first second err : ℝ)
    (h : total ≤ hit+first+second) (h₁ : first ≤ err) (h₂ : second ≤ err) :
    total-2*err ≤ hit := by linarith

theorem conditional_payment (mass hit q f : ℝ) (hm : 0 < mass)
    (h : mass*hit ≤ f*q) : hit ≤ f*q/mass := by
  apply (le_div_iff₀ hm).mpr
  rw [mul_comm]
  exact h

theorem tilted_quadratic (a b e : ℝ) (_ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (h : a^2 ≤ a*b+e^2) : a ≤ b+e := by
  by_contra! q
  have hp : e*(a-e) ≥ 0 := mul_nonneg he (by linarith)
  have hh : 0 < a*(a-b-e) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem list_mass (a p q : ℝ) (ha : 0 ≤ a) (h : a/2 ≤ p) (h' : p^2 ≤ q) :
    a^2 ≤ 4*q := by nlinarith

theorem entropy_rate (a d c h : ℝ) (hc : 0 < c)
    (h1 : d*a^2 ≤ c*(1+h)) : d*a^2/c-1 ≤ h := by
  rw [sub_le_iff_le_add]
  apply (div_le_iff₀ hc).mpr
  linarith

theorem selected_lower (a b p h : ℝ) (hs : 0 < p) (he : a^2 ≤ p*b)
    (hb : b ≤ h) : a^2/p ≤ h := by
  apply (div_le_iff₀ hs).mpr
  nlinarith

end Joint65

#print axioms Joint65.left_defect
#print axioms Joint65.right_defect
#print axioms Joint65.triangular_remainder
#print axioms Joint65.triangular
#print axioms Joint65.restore_multiplier
#print axioms Joint65.opposite_block
#print axioms Joint65.right_shell
#print axioms Joint65.telescope_edges
#print axioms Joint65.derivative_split
#print axioms Joint65.derivative_other
#print axioms Joint65.derivative_product
#print axioms Joint65.derivative_inverse
#print axioms Joint65.difference_time
#print axioms Joint65.shell_commute
#print axioms Joint65.carry_budget
#print axioms Joint65.positive_remainder
#print axioms Joint65.block_budget
#print axioms Joint65.sum_squares
#print axioms Joint65.tail_lost
#print axioms Joint65.two_flip_phase
#print axioms Joint65.deleted_site
#print axioms Joint65.ratio_bounds
#print axioms Joint65.ratio_floor
#print axioms Joint65.binary_mass
#print axioms Joint65.integral_split
#print axioms Joint65.exponent_checks
#print axioms Joint65.count_survivors
#print axioms Joint65.union_exclusion
#print axioms Joint65.conditional_payment
#print axioms Joint65.tilted_quadratic
#print axioms Joint65.list_mass
#print axioms Joint65.entropy_rate
#print axioms Joint65.selected_lower
