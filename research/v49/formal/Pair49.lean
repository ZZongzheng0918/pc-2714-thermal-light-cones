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

/- Auxiliary identities for note 49. All hypotheses are explicit. -/
noncomputable section
namespace Joint49

theorem split_products {R : Type*} [Ring R] (b d p q : R) :
    b*d-d*b = (b-p)*d+p*(d-q)-(d-q)*b-q*(b-p)+(p*q-q*p) := by
  noncomm_ring

theorem commuting_cuts {R : Type*} [Ring R] (b d p q : R) (h : p*q=q*p) :
    b*d-d*b = (b-p)*d+p*(d-q)-(d-q)*b-q*(b-p) := by
  rw [split_products b d p q, h, sub_self, add_zero]

theorem split_cut_bound (x a b : ℝ) (hx : x^2 ≤ 4*(a+b)) :
    x^4 ≤ 32*(a^2+b^2) := by
  have h := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 4*(a+b)+x^2 by nlinarith [sq_nonneg x])
  nlinarith [sq_nonneg (a-b)]

theorem nested_tail {R : Type*} [Ring R] (p q : R) (hp : p*q=p) :
    (1-p)*(1-q)=1-q := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]

theorem orthogonal_increment {R : Type*} [Ring R] (p q : R)
    (hp : p*p=p) (hq : q*q=q) (h : p*q=p) (h' : q*p=p) :
    (q-p)*(q-p)=q-p := by
  rw [sub_mul, mul_sub, mul_sub, hq, h', h, hp, sub_self, sub_zero]

theorem complement_cross (p q : ℝ) (h : p+q=0) : -q=p := by linarith

theorem mr_dilation (u s w d : ℝ) (hs : 0 < s) (hd : 0 < d) (hw : w=s*d) :
    (u/s)^2=(u*d/w)^2 := by
  rw [hw]
  field_simp

theorem dilation_displacement (x y c w : ℝ) :
    (x/w)*(2*y*c-2*c)/2 = -(x/w)*(1-y)*c := by ring

theorem dilation_current (x y c : ℝ) :
    x*(2*y*c-2*c)/2 = -x*(1-y)*c := by ring

theorem tilt_exponent (s l r u z : ℝ) :
    z*(s*l-u-1/2)-z*(s*r-u-1/2) = -z*s*(r-l) := by ring

theorem tilt_slope (s l r c : ℝ) (h : 0 < s) :
    (-1/s)*(-s*(r-l)*c) = (r-l)*c := by
  field_simp

theorem centered_commutator {R : Type*} [Ring R] (a l z : R)
    (h : a*z=z*a) : a*(l-z)-(l-z)*a=a*l-l*a := by
  rw [mul_sub, sub_mul, h]
  noncomm_ring

theorem signed_pair (p q b : ℝ) :
    (p+q-2*b)/2 - (p+q+2*b)/2 = -2*b := by ring

theorem normalized_overlap (c x y r : ℝ) (hx : 0 < x) (hy : 0 < y)
    (h : c*(x*y) ≤ r) : c ≤ r/(x*y) :=
  (le_div_iff₀ (mul_pos hx hy)).mpr h

theorem retained_weight (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem center_loss (A B C r : ℝ) (h : A+B+C ≥ r)
    (ha : A ≤ r/4) (hc : C ≤ r/4) : B ≥ r/2 := by linarith

theorem scale_conversion (n t s e l : ℝ) (ht : 0 < t) (hs : 0 < s)
    (he : 0 < e) (hl : 0 < l) (hn : 0 ≤ n) (h : s ≤ t*e^2)
    (k : e*l ≤ 1) : n/t ≤ n*e/(s*l) := by
  apply (div_le_div_iff₀ ht (mul_pos hs hl)).mpr
  calc
    n*(s*l) ≤ n*(t*e^2*l) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h hl.le) hn
    _ = n*e*t*(e*l) := by ring
    _ ≤ n*e*t*1 := mul_le_mul_of_nonneg_left k (by positivity)
    _ = _ := by ring

theorem packet_overlap (x y d : ℝ) (h : x*y ≥ d/2) :
    x^2+y^2 ≥ d := by nlinarith [sq_nonneg (x-y)]

theorem oscillation_bound (a b s v : ℝ) (h : a ≥ 4*v)
    (h₁ : b ≤ v) (h₂ : s ≤ v) : a-b-s ≥ 2*v := by linarith

theorem frequency_gain (a b c : ℝ) (h : b ≥ a) :
    c^2*b ≥ c^2*a := mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem norm_compression (d x y : ℝ) :
    (d*y)^2+(-d*x)^2=d^2*(x^2+y^2) := by ring

theorem threshold_lower (total small v : ℝ)
    (ht : total ≥ v) (hs : small ≤ v/2) : total-small ≥ v/2 := by linarith

theorem off_diagonal (x y z : ℝ) :
    (x+y+z)^2-(x^2+y^2+z^2)=2*(x*y+x*z+y*z) := by ring

theorem convex_lower (x y t v : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (h : x ≥ v) (k : y ≥ v) : t*x+(1-t)*y ≥ v := by
  nlinarith [mul_nonneg ht (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr k)]

theorem weighted_square (c v a b : ℝ) (h : c*v ≤ a) (k : 0 ≤ c*v)
    (hu : a^2 ≤ b) : c^2*v^2 ≤ b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+c*v by linarith)]

theorem diagonal_removal (all diag c v N : ℝ) (_hn : 0 < N)
    (h : c^2*v^2 ≤ all/N^2) :
    c^2*v^2-diag/N^2 ≤ (all-diag)/N^2 := by
  rw [sub_div]
  exact sub_le_sub_right h _

theorem phase_correction {R : Type*} [Ring R] [StarRing R] (z u : R)
    (h : star u*u=1) (k : z*u=u*z) : z-star u*z*u=0 := by
  rw [mul_assoc, k, ← mul_assoc, h, one_mul, sub_self]

theorem two_cell_velocity (a b c t : ℝ) :
    (c-a)/(2*t)=((b-a)/t+(c-b)/t)/2 := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem child_variance (a b m : ℝ) (h : m=(a+b)/2) :
    ((a-m)^2+(b-m)^2)/2=(a^2+b^2)/2-m^2 := by
  rw [h]
  ring

theorem three_levels (a b c d u v m : ℝ)
    (hu : u=(a+b)/2) (hv : v=(c+d)/2) (hm : m=(u+v)/2) :
    (a-m)^2+(b-m)^2+(c-m)^2+(d-m)^2 =
    (a-u)^2+(b-u)^2+(c-v)^2+(d-v)^2+2*((u-m)^2+(v-m)^2) := by
  rw [hm, hu, hv]
  ring

theorem small_variance_branch (x y p b : ℝ)
    (hp : 0 ≤ p) (hq : p ≤ 1) (h : p*x+(1-p)*y ≤ b) :
    x ≤ b ∨ y ≤ b := by
  by_cases hx : x ≤ b
  · exact Or.inl hx
  right
  by_contra hy
  have hx' : 0 < x-b := sub_pos.mpr (lt_of_not_ge hx)
  have hy' : 0 < y-b := sub_pos.mpr (lt_of_not_ge hy)
  by_cases h1 : p=1
  · subst p
    linarith
  have hp' : 0 < 1-p := sub_pos.mpr (lt_of_le_of_ne hq h1)
  nlinarith [mul_nonneg hp hx'.le, mul_pos hp' hy']

theorem column_exponent (d m w δ : ℝ)
    (hd : 0 < d) (hm : d ≤ m) (hw : 0 < w) (h : m/w ≤ d*δ) :
    m/w^2 ≤ d*δ^2 := by
  have hm' : 0 < m := lt_of_lt_of_le hd hm
  have e := mul_le_mul h h (by positivity) (le_trans (by positivity) h)
  have k : m^2/w^2 ≤ d^2*δ^2 := by
    rw [← div_pow, ← mul_pow]
    simpa only [pow_two] using e
  apply le_of_mul_le_mul_left _ hm'
  calc
    m * (m / w^2) = m^2 / w^2 := by ring
    _ ≤ d^2*δ^2 := k
    _ = d*(d*δ^2) := by ring
    _ ≤ m*(d*δ^2) := mul_le_mul_of_nonneg_right hm (by positivity)

theorem same_position_center {R : Type*} [Ring R] (p s t a b : R)
    (hs : s*a=1) (ht : t*b=1) (z : R)
    (ha : z*a=a*z) (hb : z*b=b*z) :
    t*(p-z)*b-s*(p-z)*a=t*p*b-s*p*a := by
  have x : t*z*b=z := by rw [mul_assoc, hb, ← mul_assoc, ht, one_mul]
  have y : s*z*a=z := by rw [mul_assoc, ha, ← mul_assoc, hs, one_mul]
  rw [mul_sub, mul_sub, sub_mul, sub_mul, x, y]
  noncomm_ring

theorem stationary_row {R : Type*} [Ring R] (p q x : R)
    (hp : p*x=x) (hq : q*x=x) : (1-p)*(q*x)=0 := by
  rw [hq, sub_mul, hp, one_mul, sub_self]

theorem remove_stationary (a b c x : ℝ) (h : c=0) :
    a+x*c+b=a+b := by rw [h, mul_zero, add_zero]

theorem boundary_pullback {R : Type*} [Ring R] (a b c d e v u : R)
    :
    (a+c-u*d*v)+u*(b+d-u*e*v)*v =
    a+u*b*v+c-u*u*e*(v*v) := by
  noncomm_ring

end Joint49
end

#print axioms Joint49.split_products
#print axioms Joint49.commuting_cuts
#print axioms Joint49.split_cut_bound
#print axioms Joint49.nested_tail
#print axioms Joint49.orthogonal_increment
#print axioms Joint49.complement_cross
#print axioms Joint49.mr_dilation
#print axioms Joint49.dilation_displacement
#print axioms Joint49.dilation_current
#print axioms Joint49.tilt_exponent
#print axioms Joint49.tilt_slope
#print axioms Joint49.centered_commutator
#print axioms Joint49.signed_pair
#print axioms Joint49.normalized_overlap
#print axioms Joint49.retained_weight
#print axioms Joint49.center_loss
#print axioms Joint49.scale_conversion
#print axioms Joint49.packet_overlap
#print axioms Joint49.oscillation_bound
#print axioms Joint49.frequency_gain
#print axioms Joint49.norm_compression
#print axioms Joint49.threshold_lower
#print axioms Joint49.off_diagonal
#print axioms Joint49.convex_lower
#print axioms Joint49.weighted_square
#print axioms Joint49.diagonal_removal
#print axioms Joint49.phase_correction
#print axioms Joint49.two_cell_velocity
#print axioms Joint49.child_variance
#print axioms Joint49.three_levels
#print axioms Joint49.small_variance_branch
#print axioms Joint49.column_exponent
#print axioms Joint49.same_position_center
#print axioms Joint49.stationary_row
#print axioms Joint49.remove_stationary
#print axioms Joint49.boundary_pullback
