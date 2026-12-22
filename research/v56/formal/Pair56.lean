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

/- Auxiliary results for note 56. -/
noncomputable section
namespace Joint56
open Finset

theorem exchange (q b c x y : ℝ) (db dc : ℝ)
    (h : db = q*x) (g : dc = q*y) :
    q*(b*y+c*x) = db*c+b*dc := by rw [h,g]; ring

theorem linear_phase (x y : ℝ) :
    2*y-(x+y) = y-x := by ring

theorem reciprocal_phase (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    1/y - 1/x = (x-y)/(x*y) := by field_simp

theorem order_diagonal (b c d : ℝ) : (b-d)-(-c-d) = b+c := by ring

theorem order_outer (a b : ℝ) : (a-b)-(a-b) = 0 := by ring

theorem same_sign (x y r : ℝ) (hr : 0 < r)
    (hx : r ≤ |x|) (hd : |x-y| < r) : 0 < x*y := by
  rcases abs_lt.mp hd with ⟨h₁,h₂⟩
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at hx
    exact mul_pos (by linarith) (by linarith)
  · rw [abs_of_neg (lt_of_not_ge h)] at hx
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem trace_budget (m a b c : ℝ)
    (h : |m-a| ≤ b) (g : |a| ≤ c) : |m| ≤ b+c := by
  have h₁ := abs_le.mp h
  have h₂ := abs_le.mp g
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem scaled_tail (m g d s : ℝ) (hs : 0 < s)
    (h : |m/s-g| ≤ d) : |m-s*g| ≤ d*s := by
  rw [show m-s*g=(m/s-g)*s by field_simp, abs_mul, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_right h hs.le

theorem tail_lower (m l r e f : ℝ) (h : |m-r| ≤ e) (g : |r-l| ≤ f) :
    l-e-f ≤ m := by
  linarith [(abs_le.mp h).1,(abs_le.mp g).1]

theorem completion {R : Type*} [Ring R] (S W : R) (h : W*W = 1-S) :
    S+W*W = 1 := by rw [h]; noncomm_ring

theorem entropy_mix (a b c d e : ℝ) (h : a+b+c ≤ d)
    (hb : 0 ≤ b) (hc : -e ≤ c) : a ≤ d+e := by linarith

theorem conditional_strip (a b c e : ℝ) (h : |c-a+b| ≤ e)
    (hb : b ≤ e) : a-2*e ≤ c := by linarith [(abs_le.mp h).1]

theorem amplified_adjoint (z p a b : ℝ) (hp : 0 ≤ p)
    (hz : z^2 ≤ p*a) (ha : a ≤ b) : z^2 ≤ p*b :=
  hz.trans (mul_le_mul_of_nonneg_left ha hp)

theorem adjoint_gain (z p t : ℝ) (hp : 0 ≤ p)
    (h : z^2 ≤ t^2*p^2) (ht : 0 ≤ t) : z ≤ t*p := by
  by_contra! k
  nlinarith [mul_nonneg ht hp, mul_pos (sub_pos.mpr k) (show 0 < z+t*p by
    linarith [mul_nonneg ht hp])]

theorem endpoint_square (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem imbalance (x y t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (h : y ≤ t*x) :
    x*y ≤ t*(x^2+y^2) := by
  nlinarith [mul_le_mul_of_nonneg_left h hx, mul_nonneg ht (sq_nonneg y)]

theorem formal_trim {R : Type*} [Ring R] (A B : R) :
    A*(1-B) - (A-B) = (1-A)*B := by noncomm_ring

theorem opposite_trim {R : Type*} [Ring R] (A B : R) :
    (1-B)*A - (A-B) = B*(1-A) := by noncomm_ring

theorem target_replacement {R : Type*} [Ring R] (A B : R) (h : B*B = B) :
    (1-B)*A*(1-B)-(A-B) =
    B*(1-A)+(1-A)*B-B*(1-A)*B := by
  calc
    _ = B*(1-A)+(1-A)*B-B*(1-A)*B+(B*B-B) := by noncomm_ring
    _ = _ := by rw [h, sub_self, add_zero]

theorem exterior {R : Type*} [Ring R] (A B : R) :
    1-A*(1-B) = B+(1-A)*(1-B) := by noncomm_ring

theorem shell_sum {R : Type*} [Ring R] (a b c d : R) :
    (b-a)+(c-b)+(d-c) = d-a := by noncomm_ring

theorem lag_error {R : Type*} [Ring R] (G U V A B : R) (h : V*U = 1) :
    G-G*V*A*(1-B)*U = G*V*(B+(1-A)*(1-B))*U := by
  rw [← exterior]
  calc
    _ = G*(V*U)-G*V*A*(1-B)*U := by rw [h,mul_one]
    _ = _ := by noncomm_ring

theorem bad_mass (m eps r : ℝ)
    (h : m ≤ 2*eps+2*r) (g : 4*r ≤ m) : m ≤ 4*eps := by linarith

theorem transport_budget (r t a : ℝ) (hr : 0 < r)
    (h : r^3 ≤ a) (g : t ≤ a*r) : r^3 + t/r ≤ 2*a := by
  linarith [(div_le_iff₀ hr).mpr g]

theorem min_budget (a b t x : ℝ) (ha : t ≤ x*a) (hb : t ≤ x*b) :
    t ≤ x*min a b := by
  rcases le_total a b with k|k
  · rw [min_eq_left k]; exact ha
  · rw [min_eq_right k]; exact hb

theorem shell_exponent (F g n : ℝ) (hf : 0 < F) (hg : 0 < g)
    (h : n ≤ g/F) : n/g^2 ≤ 1/(F*g) := by
  have k := (le_div_iff₀ hf).mp h
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right k hg.le]

theorem common_center (u w x y f a : ℝ)
    (hy : u ≤ y) (hy' : y ≤ u+a) (hw : w ≤ y) (hw' : y ≤ w+f)
    (hf : 0 < f) (ha : a ≤ f) (hx : |x-u| ≤ 16*a) : |x-w| ≤ 18*f := by
  have h := abs_le.mp hx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem common_window (w t x f : ℝ) (h : |x-w| ≤ 18*f)
    (g : |t-x| ≤ f) (hf : 0 ≤ f) : |t-w| ≤ 100*f := by
  have h₁ := abs_le.mp h
  have h₂ := abs_le.mp g
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem displaced_mark (u z F R : ℝ) (h : |z-u| ≤ 40*F) (hR : F ≤ R) :
    21*F ≤ (u-3*F)-(z-64*R) := by linarith [(abs_le.mp h).2]

theorem nested_mass (p m c l u : ℝ) (hc : 0 ≤ c)
    (hp : c*m ≤ p) (hm : l*u ≤ m) : c*l*u ≤ p := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hm hc).trans hp

theorem simultaneous_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i :=
  Finset.sum_le_sum h

theorem grid_cauchy (m r E k : ℝ) (h : k ≤ m+r) (g : r^2 ≤ E)
    (hr : 0 ≤ r) (hm : 0 ≤ m) (hk : 0 ≤ k) :
    k^2 ≤ 2*m^2+2*E := by
  nlinarith [sq_nonneg (m-r), mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (m+r)+k by linarith)]

theorem moment_lower (a b v : ℝ) (h : v ≤ a+b) (g : 2*a ≤ v) (hv : 0 ≤ v) :
    v^2 ≤ 4*b^2 := by
  nlinarith [mul_nonneg (show 0 ≤ 2*b-v by linarith)
    (show 0 ≤ 2*b+v by linarith)]

theorem activity_mass (D M B r : ℝ) (h : D ≤ r+M*B) (g : 2*r ≤ D)
    (hm : 0 < M) : D/(2*M) ≤ B := by
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem drop_small (K a b : ℝ) (h : a ≤ K) (g : 2*b ≤ a) :
    a/2 ≤ K-b := by linarith

theorem active_cells (m N c : ℝ) (hc : 0 < c) (h : m ≤ N*c) :
    m/c ≤ N := (div_le_iff₀ hc).mpr h

theorem local_min (e a b x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : e ≤ a+x) (g : e ≤ b+y) : e ≤ min a b + (x+y) := by
  rcases le_total a b with k|k
  · rw [min_eq_left k]; linarith
  · rw [min_eq_right k]; linarith

theorem quadratic_replacement (x a b : ℝ) (hx : 0 ≤ x)
    (h : x ≤ a+b) : x^2 ≤ 2*a^2+2*b^2 := by
  nlinarith [sq_nonneg (a-b), mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ a+b+x by linarith)]

theorem sum_cost {ι : Type*} (s : Finset ι) (a b err : ι → ℝ)
    (h : ∀ i ∈ s, a i ≤ b i + err i) (k : ℝ)
    (bound : ∑ i ∈ s, err i ≤ k) :
    ∑ i ∈ s, a i ≤ (∑ i ∈ s, b i)+k := by
  have g := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib] at g
  exact g.trans (add_le_add_right bound _)

theorem center_count (F m : ℝ) (h : 1 ≤ F) (hm : 0 ≤ m) :
    (40*F+1)*m ≤ 41*F*m := by
  exact mul_le_mul_of_nonneg_right (by linarith) hm

theorem entropy_conversion (e h p d a : ℝ) (hd : 0 < d)
    (he : h ≤ e) (g : a ≤ p+h/d) : a ≤ e/d+p := by
  linarith [div_le_div_of_nonneg_right he hd.le]

end Joint56
end

#print axioms Joint56.exchange
#print axioms Joint56.linear_phase
#print axioms Joint56.reciprocal_phase
#print axioms Joint56.order_diagonal
#print axioms Joint56.order_outer
#print axioms Joint56.same_sign
#print axioms Joint56.trace_budget
#print axioms Joint56.scaled_tail
#print axioms Joint56.tail_lower
#print axioms Joint56.completion
#print axioms Joint56.entropy_mix
#print axioms Joint56.conditional_strip
#print axioms Joint56.amplified_adjoint
#print axioms Joint56.adjoint_gain
#print axioms Joint56.endpoint_square
#print axioms Joint56.imbalance
#print axioms Joint56.formal_trim
#print axioms Joint56.opposite_trim
#print axioms Joint56.target_replacement
#print axioms Joint56.exterior
#print axioms Joint56.shell_sum
#print axioms Joint56.lag_error
#print axioms Joint56.bad_mass
#print axioms Joint56.transport_budget
#print axioms Joint56.min_budget
#print axioms Joint56.shell_exponent
#print axioms Joint56.common_center
#print axioms Joint56.common_window
#print axioms Joint56.displaced_mark
#print axioms Joint56.nested_mass
#print axioms Joint56.simultaneous_sum
#print axioms Joint56.grid_cauchy
#print axioms Joint56.moment_lower
#print axioms Joint56.activity_mass
#print axioms Joint56.drop_small
#print axioms Joint56.active_cells
#print axioms Joint56.local_min
#print axioms Joint56.quadratic_replacement
#print axioms Joint56.sum_cost
#print axioms Joint56.center_count
#print axioms Joint56.entropy_conversion
