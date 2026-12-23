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

/- Auxiliary algebra for score transport in note 68. -/
noncomputable section
namespace Joint68

theorem difference_sq (x y : ℝ) : x^2-y^2=(x-y)*(x+y) := by ring

theorem shortened_column (x e : ℝ) : (x-e)^2 ≤ 2*x^2+2*e^2 := by
  nlinarith [sq_nonneg (x+e)]

theorem compose_error {R : Type*} [Ring R] (f a y b g : R) :
    f*(a*b)-(a*b)*g=(f*a-a*y)*b+a*(y*b-b*g) := by noncomm_ring

theorem move_cut {R : Type*} [Ring R] (p f g : R) :
    p*f-g*p=p*(f-g)+(p*g-g*p) := by noncomm_ring

theorem suffix_difference {R : Type*} [Ring R] (x y p : R) (h : x*y=y*x) :
    (x*x-y*y)*p=(x+y)*((x-y)*p) := by
  rw [← mul_assoc, add_mul, mul_sub, mul_sub,h]
  noncomm_ring

theorem commuting_differences {R : Type*} [Ring R] (f g u v z : R)
    (h : f*g=g*f) (k : u*v=v*u) :
    f*(g*z-z*v)-(g*z-z*v)*u = g*(f*z-z*u)-(f*z-z*u)*v := by
  simp only [mul_sub, sub_mul]
  rw [← mul_assoc f g, h, mul_assoc z v, ← k]
  noncomm_ring

theorem composition_tilt {R : Type*} [Ring R] (f v g u m p : R) (h : g*u=1) :
    (f*v*g)*(u*m*p)=f*v*m*p := by
  simp only [mul_assoc]
  rw [← mul_assoc g u,h,one_mul]

theorem exact_intertwine {R : Type*} [Ring R] (f g v m : R) (h : f*v=v*g) :
    f*(v*m)=v*(g*m) := by rw [← mul_assoc, h, mul_assoc]

theorem score_cost (f r g e : ℝ) (h : |g-(f-r)| ≤ e) :
    f-r-e ≤ g ∧ g ≤ f-r+e := by
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor <;> linarith

theorem rounded_drop (f r g y e l : ℝ) (h : |g-(f-r)| ≤ e)
    (k : |y-g| ≤ l+1) : |(f-y)-r| ≤ e+1+l := by
  obtain ⟨a,b⟩ := abs_le.mp h
  obtain ⟨c,d⟩ := abs_le.mp k
  apply abs_le.mpr
  constructor <;> linarith

theorem drop_window (d r x u : ℝ) (h : |d-x| ≤ u) (a : r ≤ x)
    (b : x < 2*r) (c : u ≤ r/2) : r/2 ≤ d ∧ d ≤ 3*r := by
  obtain ⟨j,k⟩ := abs_le.mp h
  constructor <;> linarith

theorem paid_sender (f c x r : ℝ) (h : c+r/4 < f) (k : x < 2*r) :
    x < 8*(f-c) := by linarith

theorem lower_receiver (f c y r : ℝ) (h : f ≤ c+r/4) (k : r/2 ≤ f-y) :
    y ≤ c-r/4 := by linarith

theorem cutoff_weight (x r a b : ℝ) (h : r/4 ≤ x) (u : 0 ≤ r)
    (v : 0 ≤ a) (k : a ≤ b) : r*a ≤ 4*x*b := by
  nlinarith [mul_le_mul_of_nonneg_left k u,
    mul_le_mul_of_nonneg_right h (le_trans v k)]

theorem shell_weight (x r a : ℝ) (h : r ≤ 4*x) (k : 0 ≤ a) :
    (2*r)*a ≤ 8*x*a := by nlinarith [mul_le_mul_of_nonneg_right h k]

theorem tilt_cost (p q t x : ℝ) (h : x-q ≤ t) (k : 0 ≤ p) :
    p*x ≤ p*q+p*t := by nlinarith [mul_le_mul_of_nonneg_left h k]

theorem right_sum (x y u v : ℝ) (b : x ≤ y) (c : v ≤ u) :
    (y-x)*v ≤ (y-x)*u := by exact mul_le_mul_of_nonneg_left c (sub_nonneg.mpr b)

theorem excess_mass (v c k d : ℝ) (a : 0 ≤ c*v) (b : c*v ≤ k*d) :
    c^2*v^2 ≤ k^2*d^2 := by nlinarith [mul_self_le_mul_self a b]

theorem product_mass (x a b : ℝ) :
    (x*a)^2+(x*b)^2=x^2*(a^2+b^2) := by ring

theorem packet_mass (x y : ℝ) :
    ((Complex.I*x + Complex.I*(Complex.I*y)) *
      star (Complex.I*x + Complex.I*(Complex.I*y))).re = x^2+y^2 := by
  simp [pow_two]
  ring

theorem opposed_sign (a b : ℂ) :
    ((a+Complex.I*b)*star (a+Complex.I*b)
      -(a-Complex.I*b)*star (a-Complex.I*b)).re =
      -4*(Complex.I*star b*a).re := by
  simp
  ring

theorem copy_cost (x n : ℝ) (hn : n ≠ 0) : n*(x/n)^2=x^2/n := by field_simp

theorem column_decrease (u v : ℝ) (a : 1 ≤ u) :
    v^2 ≤ u*v^2 := by nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg v)]

theorem reciprocal_mass (x h : ℝ) (hx : x ≠ 0) (hh : h ≠ 0) :
    x*(1/(2*h*x))^2=(1/x)/(4*h^2) := by field_simp; norm_num

theorem moment_normalization (x h : ℝ) (hh : h ≠ 0) (k : h^2=x) :
    x/(4*h^2)=1/4 := by rw [← k]; field_simp

theorem amplitude_sum (x h : ℝ) (hh : h ≠ 0) (k : h^2=x) :
    x/(2*h)=h/2 := by rw [← k]; field_simp

theorem source_mass (p m : ℝ) (h : p^2+m=1) (k : m ≤ 1/4) :
    3/4 ≤ p^2 := by linarith


theorem bin_pair (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem filtered_energy (s p d k : ℝ) (hk : 0 ≤ k)
    (a : p/4 ≤ s) (b : d ≤ k*p) : d ≤ 4*k*s := by
  nlinarith [mul_le_mul_of_nonneg_left a hk]

theorem lower_tail_loss (a b c n : ℝ) :
    (c-a*n)+(b*n-c)=(b-a)*n := by ring

theorem compressed_gain (x e : ℝ) (hx : 1/2 ≤ x) (he : e ≤ 1/10) :
    2/5 ≤ x-e := by linarith

theorem power_gap (x : ℝ) :
    8*(4*x/1000)^2 ≤ x^2/10 := by nlinarith [sq_nonneg x]

theorem recovery_high (x : ℝ) : x^2/2 ≤ 6*(x/2)^2 := by
  nlinarith [sq_nonneg x]

end Joint68
#print axioms Joint68.difference_sq
#print axioms Joint68.shortened_column
#print axioms Joint68.compose_error
#print axioms Joint68.move_cut
#print axioms Joint68.suffix_difference
#print axioms Joint68.commuting_differences
#print axioms Joint68.composition_tilt
#print axioms Joint68.exact_intertwine
#print axioms Joint68.score_cost
#print axioms Joint68.rounded_drop
#print axioms Joint68.drop_window
#print axioms Joint68.paid_sender
#print axioms Joint68.lower_receiver
#print axioms Joint68.cutoff_weight
#print axioms Joint68.shell_weight
#print axioms Joint68.tilt_cost
#print axioms Joint68.right_sum
#print axioms Joint68.excess_mass
#print axioms Joint68.product_mass
#print axioms Joint68.packet_mass
#print axioms Joint68.opposed_sign
#print axioms Joint68.copy_cost
#print axioms Joint68.column_decrease
#print axioms Joint68.reciprocal_mass
#print axioms Joint68.moment_normalization
#print axioms Joint68.amplitude_sum
#print axioms Joint68.source_mass
#print axioms Joint68.bin_pair
#print axioms Joint68.filtered_energy
#print axioms Joint68.lower_tail_loss
#print axioms Joint68.compressed_gain
#print axioms Joint68.power_gap
#print axioms Joint68.recovery_high
