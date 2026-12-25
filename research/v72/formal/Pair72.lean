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

/- Auxiliary algebra from the simultaneous cut argument.
   No operator estimates or asymptotic statements are assumed formalized. -/
noncomputable section
namespace Joint72

section Algebra
variable {A : Type*} [Ring A]

theorem near_complements (p q : A) :
    (1-p)*(1-q)-(1-q)*(1-p)=p*q-q*p := by noncomm_ring

theorem nested_commutator (p q : A) :
    (1-q)*p-p*(1-q)=p*q-q*p := by noncomm_ring

theorem separated_upper (p a e : A) (hp : p*p=p) :
    p*a*e-p*a*p*(p*e)=p*(p*a-a*p)*e := by
  have h : p*a*p*(p*e) = p*a*p*e := by
    rw [← mul_assoc, mul_assoc (p*a) p p, hp]
  rw [h, mul_sub, ← mul_assoc p p a, hp]
  noncomm_ring

theorem shell_error (p a : A) :
    a-p*a*p=(1-p)*a+p*a*(1-p) := by noncomm_ring

theorem double_local (p a b : A) (ha : p*a=a) (hb : b*p=b) :
    p*(a*b)*p=a*b := by rw [← mul_assoc, ha, mul_assoc, hb]

theorem shell_difference (a b p q : A) :
    (a-p*a*p)-(b-q*b*q)=(a-b)-(p*a*p-q*b*q) := by noncomm_ring

theorem common_phase (z x y a c : A) (h : a+c=0) :
    x*a+y*c=(x-z)*a+(y-z)*c := by
  have hz : z*a+z*c=0 := by rw [← mul_add,h,mul_zero]
  calc
    _ = x*a+y*c-(z*a+z*c) := by rw [hz, sub_zero]
    _ = _ := by noncomm_ring

theorem projected_product (q a l : A) (h : q*q=q) :
    a*(q*l-l*q)*a=(a*q)*(q*l*a)-(a*l*q)*(q*a) := by
  have h1 : a*q*(q*l*a)=a*q*l*a := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc a q q,h]
  have h2 : a*l*q*(q*a)=a*l*q*a := by
    rw [← mul_assoc, mul_assoc (a*l) q q,h]
  rw [h1,h2]
  noncomm_ring

theorem turning (u v p : A) :
    u*p*v-v*p*u=(u-v)*p*v+v*p*(v-u) := by noncomm_ring

theorem first_difference (p q l : A) :
    (p*l-l*p)-(q*l-l*q)=(p-q)*l-l*(p-q) := by noncomm_ring

theorem packet_pair (x y a b : A) :
    (x+a)*(y+b)-x*y=x*b+a*y+a*b := by noncomm_ring

theorem compressed_defect (d m : A) :
    m-d*m*d=(1-d)*m+d*m*(1-d) := by noncomm_ring

theorem change_generator (a l g : A) :
    a*l-l*a-(a*g-g*a)=a*(l-g)-(l-g)*a := by noncomm_ring
end Algebra

theorem gap_cost (x y r : ℝ) (h : r*x ≤ y) (t : 0 < r) :
    x ≤ y/r := (le_div_iff₀ t).2 (by rwa [mul_comm])

theorem absorb_dyadic (x y c : ℝ) (h : x ≤ y/2+c) (a : y ≤ 2*c) :
    x ≤ 2*c := by linarith

theorem lattice_error (x y v : ℝ) (a : x ≥ v) (b : y ≤ v/2) :
    x-y ≥ v/2 := by linarith

theorem simultaneous_trace (k a b : ℝ) (h : 4*a ≤ k) (g : 4*b ≤ k) :
    k-a-b ≥ k/2 := by linarith

theorem gram_transfer (x y m v : ℝ) (a : x ≥ v/2) (b : y ≤ v/4)
    (c : m ≤ 4) (t : 0 ≤ v) : x-y ≥ v*m/16 := by
  nlinarith [mul_le_mul_of_nonneg_left c t]

theorem small_gram (k a : ℝ) (h : 4*a ≤ 2*k) : k-a ≥ k/2 := by linarith

theorem orthant_flip (x y : ℝ) :
    (1+y)/2*x+(1-y)/2*(-x)=y*x := by ring

theorem flip_positive (y : ℝ) (a : -1 ≤ y) (b : y ≤ 1) :
    0 ≤ (1+y)/2 ∧ 0 ≤ (1-y)/2 := by constructor <;> linarith

theorem flipped_sum (y : ℝ) : (1+y)/2+(1-y)/2=1 := by ring

theorem shift_difference (d e p q : ℝ) :
    d*(p-q)-e*(p+q)=(d-e)*p-(d+e)*q := by ring

theorem paired_energy (v x : ℝ) (h : v ≤ x) (a : 0 ≤ v) :
    2*v^2 ≤ x^2+(-x)^2 := by nlinarith

theorem affine_diagonal (x y b : ℂ) (h : x+y=1) :
    x*(2*b)+y*(2*b)=2*b := by rw [← add_mul,h,one_mul]

theorem box_zero (x y a : ℂ) (h : x=0) : a*x*y=0 := by rw [h]; ring

theorem affine_zero (x y : ℂ) : x*0+y*0=0 := by ring

theorem source_shift (z x y e : ℂ) :
    z*(x-y)-e*x=(z-e)*x-z*y := by ring

theorem multiplier_difference (z f g : ℂ) : z*f-z*g=z*(f-g) := by ring

theorem weighted_main (x y a b : ℂ) :
    (a*x)*(b*y)=(a*b)*(x*y) := by ring

theorem gap_translation (x y z : ℝ) : (y+z)-(x+z)=y-x := by ring

theorem cauchy_local (x y b : ℝ) (h : y^2 ≤ b^2) :
    b^2+(x+y)^2 ≤ 3*(b^2+x^2) := by nlinarith [sq_nonneg (x-y)]

theorem circle_margin (x b : ℝ) (h : b ≤ x) :
    x-3*b/4 ≥ x/4 := by linarith

theorem packet_weight (a b : ℝ) :
    a^2+b^2-2*a*b=(a-b)^2 := by ring

theorem two_tails (a b c : ℝ) (ha : a ≤ c) (hb : b ≤ c) :
    a+b ≤ 2*c := by linarith

theorem opposite_bins (x y d : ℝ) (a : x-y ≤ d) (b : y-x ≤ d) :
    -d ≤ -x-(-y) ∧ -x-(-y) ≤ d := by constructor <;> linarith

theorem cycle_arrival (n u t : ℝ) (h : 12*n/5 ≤ u*t) :
    u*t-2*n ≥ 2*n/5 := by linarith

theorem cycle_spacing (a b x y d : ℝ) (h : b-a ≥ 10*d)
    (ha : x ≤ a+2*d) (hb : b-2*d ≤ y) : y-x ≥ 6*d := by linarith

theorem transpose_sizes (x : ℝ) :
    x*(x+1)/2 + x*(x-1)/2=x^2 := by ring

theorem transpose_excess (x : ℝ) :
    x*(x+1)/2 - x*(x-1)/2=x := by ring

theorem crop_product (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by
  nlinarith [sq_nonneg (a-b)]
theorem inverse_filter (a x g w : ℝ) (h : a ≠ 0) (u : w ≠ 0) :
    (a^2*w*g)*(x/(a*w))=a*x*g := by field_simp

theorem three_atoms (x c t : ℝ) :
    c+t-(t/2)*x-(t/2)*x=c+t*(1-x) := by ring

theorem tilted_atoms (x y t : ℝ) :
    t*(x+y)/2-(t/2)*x-(t/2)*y=0 := by ring

theorem atom_lower (c x t : ℝ) (u : 0 ≤ t) (h : x ≤ 1) :
    c ≤ c+t*(1-x) := by nlinarith

theorem rank_budget (r n y : ℝ) (h : r ≤ n) (u : 0 ≤ y) :
    r*y ≤ n*y := mul_le_mul_of_nonneg_right h u

theorem singular_removal (x a : ℝ) (ha : a ≠ 0) :
    x+a*(-x/a)=0 := by field_simp; ring

theorem restricted_inverse {R : Type*} [Ring R] (q m : R) (h : q*q=q) :
    q*(m-q*m*q)*q=0 := by
  have h1 : q*(q*m*q)*q=q*m*q := by
    rw [← mul_assoc, ← mul_assoc, h, mul_assoc (q*m) q q,h]
  rw [mul_sub,sub_mul,h1,sub_self]

end Joint72
end
#print axioms Joint72.near_complements
#print axioms Joint72.nested_commutator
#print axioms Joint72.separated_upper
#print axioms Joint72.shell_error
#print axioms Joint72.double_local
#print axioms Joint72.shell_difference
#print axioms Joint72.common_phase
#print axioms Joint72.projected_product
#print axioms Joint72.turning
#print axioms Joint72.first_difference
#print axioms Joint72.packet_pair
#print axioms Joint72.compressed_defect
#print axioms Joint72.change_generator
#print axioms Joint72.gap_cost
#print axioms Joint72.absorb_dyadic
#print axioms Joint72.lattice_error
#print axioms Joint72.simultaneous_trace
#print axioms Joint72.gram_transfer
#print axioms Joint72.small_gram
#print axioms Joint72.orthant_flip
#print axioms Joint72.flip_positive
#print axioms Joint72.flipped_sum
#print axioms Joint72.shift_difference
#print axioms Joint72.paired_energy
#print axioms Joint72.affine_diagonal
#print axioms Joint72.box_zero
#print axioms Joint72.affine_zero
#print axioms Joint72.source_shift
#print axioms Joint72.multiplier_difference
#print axioms Joint72.weighted_main
#print axioms Joint72.gap_translation
#print axioms Joint72.cauchy_local
#print axioms Joint72.circle_margin
#print axioms Joint72.packet_weight
#print axioms Joint72.two_tails
#print axioms Joint72.opposite_bins
#print axioms Joint72.cycle_arrival
#print axioms Joint72.cycle_spacing
#print axioms Joint72.transpose_sizes
#print axioms Joint72.transpose_excess
#print axioms Joint72.crop_product
#print axioms Joint72.inverse_filter
#print axioms Joint72.three_atoms
#print axioms Joint72.tilted_atoms
#print axioms Joint72.atom_lower
#print axioms Joint72.rank_budget
#print axioms Joint72.singular_removal
#print axioms Joint72.restricted_inverse
