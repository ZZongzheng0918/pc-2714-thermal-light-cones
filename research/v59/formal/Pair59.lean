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

/- Auxiliary finite algebra and estimates for research note 59. -/
noncomputable section
namespace Joint59

theorem pair_open (u v a : ℝ) (ha : 0 ≤ a) (hu : a ≤ u) (hv : a ≤ v) :
    0 ≤ u*v-a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

theorem empty_split (u v a : ℝ) : a^2 + (u*v-a^2) = u*v := by ring

theorem paired_swap (a b c d : ℝ) :
    (a*c+b*d)-(a*d+b*c) = (a-b)*(c-d) := by ring

theorem disconnected (a b good e f : ℝ) (ha : a = good+e)
    (hb : b = good+f) : a-b = e-f := by linarith

theorem connected_cost (a b good e f z : ℝ) (ha : a = good+e)
    (hb : b = good+f) (he : |e| ≤ z) (hf : |f| ≤ z) :
    |a-b| ≤ 2*z := by
  rw [disconnected a b good e f ha hb]
  exact le_trans (abs_sub e f) (by linarith)

theorem cut_sum (a b d : ℝ) (h : d ≤ a+b) :
    d/2 ≤ a ∨ d/2 ≤ b := by
  by_cases ha : d/2 ≤ a
  · exact Or.inl ha
  · exact Or.inr (by linarith)

theorem closure (g f c b : ℝ) (hg : g ≤ c*b) (hf : f ≤ c*b) :
    g+f ≤ 2*c*b := by linarith

theorem schur_entry (a b k : ℝ) (hk : 0 ≤ k) :
    2*k*a*b ≤ k*a^2+k*b^2 := by
  nlinarith [mul_nonneg hk (sq_nonneg (a-b))]

theorem gram_triangle (a b : ℝ) :
    (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]

theorem relative_diagonal (p q delta : ℝ) (hp : 0 < p)
    (h : p+q/p ≤ delta) : q+p^2 ≤ p*delta := by
  have k := (div_le_iff₀ hp).mp (show q/p ≤ delta-p by linarith)
  nlinarith

theorem flag_ratio (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ≤ h) (h2 : b ≤ h) : a*b ≤ h^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem two_sides (r s x y : ℝ) (h1 : r ≤ x) (h2 : s ≤ y) :
    r+s ≤ x+y := by linarith

theorem conditional_score (x y a b : ℝ) :
    (x-a)*(y-b) = x*y - x*b - a*y+a*b := by ring

theorem variance_loss (x y : ℝ) : (x-y)^2 = x^2-2*x*y+y^2 := by ring

theorem curvature (a b c : ℝ)
    (k : 2*c ≤ a+b) : c ≤ (a+b)/2 := by linarith

theorem margin (A t m c : ℝ) (h : 4*A*t ≤ c*m) :
    -c*m + 2*A*t ≤ -c*m/2 := by linarith

theorem slope (u v k : ℝ) (hv : 0 < v)
    (hk : u ≤ k*v) : u/v ≤ k := (div_le_iff₀ hv).mpr hk

theorem tilt_split (p t a z : ℝ) :
    (p-t*z)-(p-t*(z+2*a)) = 2*a*t := by ring

theorem truncation {R : Type*} [Ring R] (A S : R) :
    A-S*A*S = (1-S)*A+S*A*(1-S) := by noncomm_ring

theorem one_diag (a b : ℝ) : 2*a*b ≤ (a+b)^2 := by
  nlinarith [sq_nonneg a,sq_nonneg b]

theorem subtraction (x d k : ℝ) (h : x^2 ≤ x*d+k) :
    x^2 ≤ d^2+2*k := by nlinarith [sq_nonneg (x-d)]

theorem one_weight (p r q b : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h : q ≤ b^2*p) : q*r ≤ b^2*(p+r)^2 := by
  have he : p*r ≤ (p+r)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h hr, mul_le_mul_of_nonneg_left he (sq_nonneg b)]

theorem memory_scale (p r : ℝ) (hp : p ≤ 1) (hr : r ≤ 1) :
    p+r ≤ 2 := by linarith

theorem low_rate (b x : ℝ) : (4*x/b)/2 = 2*x/b := by ring

theorem contour (x y a : ℝ) :
    a*y + a^2/2 - (y-x+a)^2/2 = a*x-(y-x)^2/2 := by ring

theorem two_contours (x y z a : ℝ) :
    a*z+a^2-(y-x+a)^2/2-(z-y+a)^2/2 =
    a*x-(y-x)^2/2-(z-y)^2/2 := by ring

theorem inserted (x y z : ℝ) : (x-y)*z = x*z-y*z := by ring

theorem threshold_weight (p a r : ℝ) (hp : 0 < p)
    (hr : 0 ≤ r) (h : r*p ≤ |a|) : r^2*p ≤ a^2/p := by
  apply (le_div_iff₀ hp).mpr
  have hz : 0 ≤ r*p := mul_nonneg hr (le_of_lt hp)
  nlinarith [sq_abs a, mul_self_le_mul_self hz h]

theorem squares (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
             sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

theorem gram_pair (a b : ℝ) :
    (a+b)^2-a^2-b^2 = 2*a*b := by ring

theorem residual (x z v : ℝ) : (x-z)*v+z*v = x*v := by ring

theorem powers (x y a : ℝ) : (x-y)*(x+y)+y^2-a = x^2-a := by ring

theorem two_classes (a b : ℝ) :
    (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]

theorem shell_product (a b c d : ℝ) :
    (a+b)*(c+d) = a*c+a*d+b*c+b*d := by ring

theorem minima (x y z e : ℝ) (hy : |x-z| ≤ e) (hz : |y-z| ≤ e) :
    x-y ≤ 2*e := by
  have h := abs_le.mp hy
  have k := abs_le.mp hz
  linarith

theorem box_gap (q A B : ℝ) (h : 1 ≤ q) (ha : 0 < A)
    (hb : q^5*A ≤ B) : q^3*A ≤ B/q := by
  have hp : 0 < q := by linarith
  apply (le_div_iff₀ hp).mpr
  have hq : 0 ≤ (q-1)*q^4*A := by
    apply mul_nonneg _ (le_of_lt ha)
    exact mul_nonneg (sub_nonneg.mpr h) (by positivity)
  nlinarith

theorem middle_count (m k s : ℝ) (hk : 0 < k) (hm : 0 ≤ m)
    (hs : s ≤ m/k) : m*s ≤ m^2/k := by
  have h := (le_div_iff₀ hk).mp hs
  apply (le_div_iff₀ hk).mpr
  nlinarith [mul_le_mul_of_nonneg_left h hm]

theorem small_time (w L B q : ℝ) (hb : 0 < B) (hq : 0 < q)
    (h1 : w ≤ B/q) (h2 : L ≤ B/q) :
    (L+w)/B ≤ 2/q := by
  apply (div_le_div_iff₀ hb hq).mpr
  linarith [(le_div_iff₀ hq).mp h1, (le_div_iff₀ hq).mp h2]

theorem high_time (w A q : ℝ) (hw : 0 < w) (hq : 0 < q)
    (h : q*A ≤ w) : 2*A/w ≤ 2/q := by
  apply (div_le_div_iff₀ hw hq).mpr
  nlinarith

theorem band_replacement (u v e : ℝ) (h : v ≤ u+e) :
    v-u ≤ e := by linarith

end Joint59
end

#print axioms Joint59.pair_open
#print axioms Joint59.empty_split
#print axioms Joint59.paired_swap
#print axioms Joint59.disconnected
#print axioms Joint59.connected_cost
#print axioms Joint59.cut_sum
#print axioms Joint59.closure
#print axioms Joint59.schur_entry
#print axioms Joint59.gram_triangle
#print axioms Joint59.relative_diagonal
#print axioms Joint59.flag_ratio
#print axioms Joint59.two_sides
#print axioms Joint59.conditional_score
#print axioms Joint59.variance_loss
#print axioms Joint59.curvature
#print axioms Joint59.margin
#print axioms Joint59.slope
#print axioms Joint59.tilt_split
#print axioms Joint59.truncation
#print axioms Joint59.one_diag
#print axioms Joint59.subtraction
#print axioms Joint59.one_weight
#print axioms Joint59.memory_scale
#print axioms Joint59.low_rate
#print axioms Joint59.contour
#print axioms Joint59.two_contours
#print axioms Joint59.inserted
#print axioms Joint59.threshold_weight
#print axioms Joint59.squares
#print axioms Joint59.gram_pair
#print axioms Joint59.residual
#print axioms Joint59.powers
#print axioms Joint59.two_classes
#print axioms Joint59.shell_product
#print axioms Joint59.minima
#print axioms Joint59.box_gap
#print axioms Joint59.middle_count
#print axioms Joint59.small_time
#print axioms Joint59.high_time
#print axioms Joint59.band_replacement
