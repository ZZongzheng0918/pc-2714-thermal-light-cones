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

/- Finite identities used in note 48. No spin-chain estimate is asserted. -/

noncomputable section
namespace Joint48

theorem covariance {R : Type*} [Ring R] (a b c x y : R) :
    a*(x*y)-(x*y)*c = (a*x-x*b)*y+x*(b*y-y*c) := by noncomm_ring

theorem compressed_commutator {R : Type*} [Ring R] [StarRing R] (a p d : R)
    (ha : star a = a) (hp : star p = p) :
    star d*(a*d-d*p)-star (a*d-d*p)*d=p*(star d*d)-(star d*d)*p := by
  simp only [star_sub, star_mul, ha, hp]
  noncomm_ring

theorem skew_split {R : Type*} [Ring R] [StarRing R] (b y r q : R)
    (h : star b = b) (hq : q = b*y-star y*b) (hr : r-star r=q) :
    r-b*y=star (r-b*y) := by
  rw [star_sub, star_mul, h]
  rw [hq] at hr
  conv_lhs => rw [sub_eq_iff_eq_add.mp hr]
  noncomm_ring

theorem extension_formula {R : Type*} [Ring R] (v w l j : R)
    (h : w*v=1) (k : j*v=w*l) :
    (l*w+v*j-v*(w*l)*w)*v=l := by
  calc
    _ = l*(w*v)+v*(j*v)-v*(w*l)*(w*v) := by noncomm_ring
    _ = _ := by rw [h,k]; noncomm_ring

theorem extension_selfadjoint {R : Type*} [Ring R] [StarRing R] (v l : R)
    (k : star v*l=star l*v) :
    star (l*star v+v*star l-v*(star v*l)*star v) =
      l*star v+v*star l-v*(star v*l)*star v := by
  simp only [star_add, star_sub, star_mul, star_star]
  rw [← k]
  noncomm_ring

theorem polar_eigen {R : Type*} [Ring R] (v p m u d : R)
    (h : m = u*p) (k : p*v=m*v*d) :
    u*m*v*d=m*v := by
  calc
    _ = u*(m*v*d) := by noncomm_ring
    _ = m*v := by rw [← k, ← mul_assoc, ← h]

theorem phase_product {R : Type*} [Ring R] (a b x y : R) :
    (a-x)*(b-y) = (a*b-x*y)-(a-x)*y-x*(b-y) := by noncomm_ring

theorem relative_phase {R : Type*} [Ring R] (a b x y z : R) :
    (a*x-x*b)*y+x*(b*y-y*z) = a*x*y-x*y*z := by noncomm_ring

theorem current_step {R : Type*} [Ring R] (u w c z x r r' : R)
    (h : w*u=1) (h₀ : z*x = r) (h₁ : z*(u*x) = r') :
    (w*c+z-w*z*u)*x=w*(c*x+u*r-r') := by
  rw [← h₀, ← h₁]
  calc
    _ = w*(c*x+(u*(z*x))-z*(u*x))+(1-w*u)*(z*x) := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem shift_correction {R : Type*} [Ring R] (u w c a b x : R)
    (h : w*u=1) :
    (w*c+a-w*b*u)*x=w*(c*x+u*(a*x)-b*(u*x)) := by
  calc
    _ = w*(c*x)+(w*u)*(a*x)-w*(b*(u*x)) := by rw [h]; noncomm_ring
    _ = _ := by noncomm_ring

theorem conjugate_selfadjoint {R : Type*} [Ring R] [StarRing R] (h a b u : R)
    (hh : star h=h) (ha : star a=a) (hb : star b=b) :
    star (h+a-star u*b*u) = h+a-star u*b*u := by
  simp only [star_add, star_sub, star_mul, star_star, hh, ha, hb]
  noncomm_ring

theorem cancel_charges (p v : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (v j+p j-p (j+1))) =
      (∑ j ∈ Finset.range n, v j) + (p 0-p n) := by
  rw [← Finset.sum_range_sub' p n, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem two_sides {R : Type*} [Ring R] (a x y : R) :
    (x+y)*a*(x+y) - x*a*x = (x+y)*a*y+y*a*x := by noncomm_ring

theorem mixed_abs (x y v : ℝ) (hx : |x| ≤ v) (hy : |y| ≤ v) :
    |x+y| ≤ 2*v := (abs_add_le _ _).trans (by linarith)

theorem finite_combo {ι : Type*} (s : Finset ι) (b w : ι → ℝ)
    (k : ℝ) (h : ∀ i ∈ s, b i ≤ k*w i) :
    (∑ i ∈ s, b i) ≤ k*∑ i ∈ s, w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

theorem angle_cost (e z x : ℝ) (h : x=e+z) :
    e*z = x^2/4-(z-x/2)^2 := by rw [h]; ring

theorem scaled_energy (s b m v : ℝ) (h : s^2 ≤ b*m) (hv : v ≤ s^2) :
    v ≤ b*m := hv.trans h

theorem gram_perturbation (x y : ℝ) :
    x^2-y^2=(x-y)*(x+y) := by ring

theorem mean_error (x y z c : ℝ) (hx : |x| ≤ c) (hy : |y| ≤ c) :
    |(z+x-y)-z| ≤ 2*c := by
  rw [show z+x-y-z=x+(-y) by ring]
  exact mixed_abs x (-y) c hx (by simpa using hy)

theorem small_derivative (a b c : ℝ) (h : ∀ t : ℝ, 0 ≤ a+b*t+c*t^2)
    (hc : 0 < c) : b^2 ≤ 4*a*c := by
  have h0 := h (-b/(2*c))
  field_simp at h0
  nlinarith

theorem earlier_columns {R ι : Type*} [Ring R] [StarRing R]
    (s : Finset ι) (x c : ι → R) (p y : R)
    (hp : star p = p) (span : p = ∑ i ∈ s, x i * c i)
    (zero : ∀ i ∈ s, star (x i) * y = 0) : p * y = 0 := by
  have hz : star y * p = 0 := by
    rw [span, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have h := congrArg star (zero i hi)
    rw [star_mul, star_star, star_zero] at h
    rw [← mul_assoc, h, zero_mul]
  have hh := congrArg star hz
  rw [star_mul, hp, star_star, star_zero] at hh
  exact hh

theorem later_increment {R : Type*} [Ring R] (p q a y : R)
    (hp : p*a=a) (hq : q*a=a) (ha : a*y=y) :
    (p-q)*y=0 := by
  calc
    (p-q)*y = ((p-q)*a)*y := by rw [mul_assoc, ha]
    _ = 0 := by rw [sub_mul, hp, hq, sub_self, zero_mul]

theorem price_energy {ι : Type*} (s : Finset ι) (m w e : ι → ℝ)
    (h : ∀ i ∈ s, e i ^ 2 ≤ (m i + w i)^2)
    (hm : (∑ i ∈ s, m i ^ 2) ≤ 1)
    (hw : (∑ i ∈ s, w i ^ 2) ≤ 100) :
    (∑ i ∈ s, e i ^ 2) ≤ 202 := by
  calc
    _ ≤ ∑ i ∈ s, (2 * m i ^ 2 + 2 * w i ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      nlinarith [h i hi, sq_nonneg (m i - w i)]
    _ ≤ 202 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith

theorem relative_normalization (p v z w k : ℝ) (hz : 0 < z) (hv : 0 < v)
    (h : p*v ≤ k*w*z) : p/z ≤ k*w/v := (div_le_div_iff₀ hz hv).mpr h

theorem cost_of_removal (w v a c : ℝ) (hv : 0 < v)
    (h : a*v ≤ c*w) : a ≤ c*w/v := (le_div_iff₀ hv).mpr h

theorem signed_selection {ι : Type*} (s : Finset ι) (f : ι → ℝ) (t : ℝ) (ht0 : 0 ≤ t)
    (h : 2 * (s.card:ℝ)*t ≤ ∑ i ∈ s, f i) :
    (s.card:ℝ)*t ≤ ∑ i ∈ s, (if t ≤ f i then f i else 0) := by
  have hv : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ((if t ≤ f i then f i else 0) + t) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases ht : t ≤ f i
    · rw [ite_eq_left ht]
      exact le_add_of_nonneg_right ht0
    · rw [ite_eq_right ht, zero_add]
      exact le_of_not_ge ht
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hv
  linarith

theorem time_reversal {R : Type*} [Ring R] (v w j z : R)
    (h : v*w=1) :
    -v*(j+z-w*z*v)*w = -v*j*w+z-v*z*w := by
  calc
    _ = -v*j*w-v*z*w+(v*w)*z*(v*w) := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem center_pair {R : Type*} [Ring R] (s t j : R)
    (h : t*s=1) : t*(-(s*s)*j*(t*t))*s= -(s*j*t) := by
  calc
    _ = -((t*s)*s*j*t*(t*s)) := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem parity_pair {R : Type*} [Ring R] (x y p q : R) :
    x*(p-q)*y-y*(p-q)*x = (x*p*y-y*p*x)-(x*q*y-y*q*x) := by
  noncomm_ring

theorem telescoping_shell (f : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (a+(i:ℤ)+1)-f (a+(i:ℤ))) =
      f (a+(n:ℤ))-f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc a (n:ℤ) 1]
    ring

theorem signed_threshold (b l u t : ℝ) (h : b=l+u) (hb : 2*t ≤ b)
    (hl : l ≤ t) : t ≤ u := by linarith

theorem physical_low (z d k v : ℝ) (hv : 0 < v) (hz : 0 < z)
    (h1 : v*z ≤ d) (h2 : d ≤ k*v*z^4) : 1 ≤ k*z^3 := by
  apply le_of_mul_le_mul_left _ (mul_pos hv hz)
  calc
    v*z*1 = v*z := by ring
    _ ≤ d := h1
    _ ≤ k*v*z^4 := h2
    _ = v*z*(k*z^3) := by ring

end Joint48
end
#print axioms Joint48.covariance
#print axioms Joint48.compressed_commutator
#print axioms Joint48.skew_split
#print axioms Joint48.extension_formula
#print axioms Joint48.extension_selfadjoint
#print axioms Joint48.polar_eigen
#print axioms Joint48.phase_product
#print axioms Joint48.relative_phase
#print axioms Joint48.current_step
#print axioms Joint48.shift_correction
#print axioms Joint48.conjugate_selfadjoint
#print axioms Joint48.cancel_charges
#print axioms Joint48.two_sides
#print axioms Joint48.mixed_abs
#print axioms Joint48.finite_combo
#print axioms Joint48.angle_cost
#print axioms Joint48.scaled_energy
#print axioms Joint48.gram_perturbation
#print axioms Joint48.mean_error
#print axioms Joint48.small_derivative
#print axioms Joint48.earlier_columns
#print axioms Joint48.later_increment
#print axioms Joint48.price_energy
#print axioms Joint48.relative_normalization
#print axioms Joint48.cost_of_removal
#print axioms Joint48.signed_selection
#print axioms Joint48.time_reversal
#print axioms Joint48.center_pair
#print axioms Joint48.parity_pair
#print axioms Joint48.telescoping_shell
#print axioms Joint48.signed_threshold
#print axioms Joint48.physical_low
