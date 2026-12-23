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

/- Auxiliary scalar results for note 58. No physical theorem is asserted here. -/
noncomputable section
namespace Joint58

theorem lag_margin (e : ℝ) (he : 0 < e) :
    (1 + e/2)*(1-e) < 1 - e/2 := by nlinarith

theorem entropy_margin (s : ℝ) (h : s < 1/10) :
    (5*s-1)/4 < -1/8 := by linarith

theorem packet_margin (s a : ℝ) (h : s < a/2) :
    s-a < -a/2 := by linarith

theorem entropy_total (s : ℝ) :
    s + (s-1)/4 = (5*s-1)/4 := by ring

theorem move_mark (b a d : ℝ) (h : a ≤ b-d) :
    a+d/4 ≤ b-3*d/4 := by linarith

theorem mark_room (b a d : ℝ) (h : b-d/2 ≤ a) :
    d/4 ≤ a-(b-3*d/4) := by linarith

theorem ledger (p a b c : ℝ) :
    p*a + p*(b-a)+p*(c-b) = p*c := by ring

theorem entropy_change (r a b u k : ℝ)
    (h : b ≤ (1+u)*a+k) (hr : 0 ≤ r) :
    r*(b-a) ≤ r*(u*a+k) := by
  apply mul_le_mul_of_nonneg_left _ hr
  linarith

theorem coarse_input (c d z : ℝ) (hd : 0 < d)
    (hz : z ≤ c+9*d/2048) :
    z-10*d < c-8*d-d/16-d := by linarith

theorem fine_support (c d y : ℝ) (hd : 0 < d)
    (h : y ≤ c+d/2048) :
    y-3*d/4 < c-d/2 := by linarith

theorem outer_multiplier (c d z : ℝ) (hd : 0 < d)
    (hz : c-9*d/2048 ≤ z) :
    c-d/8+d/16 < z := by linarith

theorem shell_cost (D u g : ℝ) (hD : 0 < D) (hg : 0 < g) :
    (g/D)*(D^2/g^3 + u^2/g^2) = D/g^2 + u^2/(g*D) := by
  field_simp

theorem real_sign (a b : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) :
    a*(a-b) = (a-b)^2/2 := by nlinarith

theorem flip_sign (a : ℝ) (ha : a^2 = 1) :
    a*(a-(-a)) = 2 := by nlinarith

theorem hit_weight (m : ℝ) (h : 0 < m) :
    m*(2/m) = 2 := by field_simp

theorem two_repairs (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a*b)*((1/a)*(1/b)) = 1 := by field_simp

theorem single_square (m M : ℝ) (h : 0 < M) (hm : M ≤ m) :
    (1/m)^2 ≤ (1/m)/M := by
  have hp : 0 < m := by linarith
  field_simp
  linarith

theorem miss_moment (w2 w q c a : ℝ) (ha : 0 ≤ a)
    (hw : w ≤ c*q) (h : w2 ≤ a*w + 2*c^2*q) :
    w2 ≤ (a*c+2*c^2)*q := by
  linarith [mul_le_mul_of_nonneg_left hw ha]

theorem variation_square (x y : ℝ) :
    (4*x+2*y)^2 ≤ 32*x^2+8*y^2 := by
  nlinarith [sq_nonneg (4*x-2*y)]

theorem orbit_dual (c q K e r v : ℝ)
    (lo : c*q^2 ≤ v) (hi : v ≤ K*q+r*q*e) (hq : 0 < q) :
    c*q ≤ K+r*e := by
  apply le_of_mul_le_mul_right _ hq
  nlinarith

theorem distance (c q K e r : ℝ)
    (h : c*q ≤ K+r*e) (hr : 0 < r) :
    (c*q-K)/r ≤ e := by
  apply (div_le_iff₀ hr).2
  linarith

theorem fallback (d q : ℝ) (hd : d^2 ≤ 4*q^2) (hq : 0 ≤ q) :
    d ≤ 2*q := by nlinarith

theorem lag_sign (s r t : ℝ) :
    t+s-(t+r) = s-r := by ring

theorem mirror (s t : ℝ) : -1-(t+s) = (-1-t)-s := by ring

theorem odd_current (x y : ℝ) (h : y = -x) :
    (x-y)/2 = x := by linarith

theorem four_residues (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
             sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

theorem signed_loss (r p m t : ℝ) (h : r ≤ m-t) :
    r+(p-m+t) ≤ p := by linarith

theorem gram_entry (a b : ℝ) :
    (a+b)^2-a^2-b^2 = 2*a*b := by ring

theorem convex_step (p q h t : ℝ) :
    (1-t)^2*p+2*(1-t)*t*h+t^2*q-p =
       2*t*(h-p)+t^2*(p-2*h+q) := by ring

theorem all_lags (p h a : ℝ) (ha : 0 ≤ a)
    (hn : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ 2*t*(h-p)+t^2*a) :
    p ≤ h := by
  by_contra! bad
  let t := min 1 ((p-h)/(a+1))
  have hpos : 0 < a+1 := by linarith
  have ht : 0 < t := lt_min (by norm_num) (div_pos (by linarith) hpos)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hb : t*(a+1) ≤ p-h := (le_div_iff₀ hpos).1 (min_le_right _ _)
  have hs := mul_le_mul_of_nonneg_left hb (le_of_lt ht)
  nlinarith [hn t ht ht1, mul_pos ht (sub_pos.mpr bad), sq_nonneg t]

theorem word_union (a b c : ℝ) :
    1-(a+b-c) = 1-a-b+c := by ring

theorem common_hit (p q : ℝ) (hp : 0 ≤ p) (k : q ≤ 1) :
    p*q ≤ p := by nlinarith

theorem field_gram (b c : ℝ) :
    c-b*b-b*b+b^2 = c-b^2 := by ring

theorem optimal_contraction (a b : ℝ) :
    1-b^2 ≤ 1+a^2-2*a*b := by
  nlinarith [sq_nonneg (a-b)]

theorem attained_distance (b : ℝ) :
    1+b^2-2*b*b = 1-b^2 := by ring

theorem optimal_unitary (b : ℝ) :
    1+(1:ℝ)^2-2*1*b = 2-2*b := by ring

theorem stable_min (a b e x : ℝ) (h : x ≤ a*b+e) :
    1-b^2-2*e ≤ 1+a^2-2*x := by
  nlinarith [sq_nonneg (a-b)]

theorem rotation_window :
    1/2-2*(1/3:ℝ) < 0 ∧ 0 < 1-2*(1/3:ℝ) := by norm_num

theorem edge_closed (w c : ℝ) (h : c ≤ w) :
    0 ≤ w-c ∧ c+(w-c)=w := by constructor <;> linarith

theorem swap_compare (A B P d : ℝ)
    (h1 : (1-d)*A ≤ P) (h2 : P ≤ A) (h3 : (1-d)*B ≤ P)
    (h4 : P ≤ B) : (1-d)*B ≤ A ∧ (1-d)*A ≤ B :=
  ⟨le_trans h3 h2, le_trans h1 h4⟩

theorem bias_norm (a b : ℝ) :
    ((a+b)^2+(a-b)^2)/2 = a^2 + b^2 := by ring

theorem signed_gap (a b c : ℝ) (ha : a^2 ≤ (1-c)*(1-b)^2)
    (hb : 0 ≤ b) (hk : b ≤ 1) :
    c*(1-b)^2 ≤ 1-a^2-b^2 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hk)]

theorem distance_expand (x y u v : ℝ) :
    x+1-2*(u+v) = x+y-2*u+1-y-2*v := by ring

theorem count_split (L f : ℝ) (hf : 0 ≤ f) :
    L*f ≤ (1+L)*f := by nlinarith

theorem poly_margin (x y : ℝ) (h : x*y ≤ 1/8) :
    x*y-1/4 ≤ -1/8 := by linarith

theorem contour_factor (w y x a : ℝ) (hw : 0 < w) :
    a*y + a^2/(2*w^2) - w^2*(y-x+a/w^2)^2/2 =
      a*x-w^2*(y-x)^2/2 := by
  field_simp
  ring

theorem spectral_rate (d b r : ℝ) (hb : 0 < b) :
    (d/2)*(4*r/b) = 2*r*d/b := by
  field_simp
  ring

end Joint58
end

#print axioms Joint58.lag_margin
#print axioms Joint58.entropy_margin
#print axioms Joint58.packet_margin
#print axioms Joint58.entropy_total
#print axioms Joint58.move_mark
#print axioms Joint58.mark_room
#print axioms Joint58.ledger
#print axioms Joint58.entropy_change
#print axioms Joint58.coarse_input
#print axioms Joint58.fine_support
#print axioms Joint58.outer_multiplier
#print axioms Joint58.shell_cost
#print axioms Joint58.real_sign
#print axioms Joint58.flip_sign
#print axioms Joint58.hit_weight
#print axioms Joint58.two_repairs
#print axioms Joint58.single_square
#print axioms Joint58.miss_moment
#print axioms Joint58.variation_square
#print axioms Joint58.orbit_dual
#print axioms Joint58.distance
#print axioms Joint58.fallback
#print axioms Joint58.lag_sign
#print axioms Joint58.mirror
#print axioms Joint58.odd_current
#print axioms Joint58.four_residues
#print axioms Joint58.signed_loss
#print axioms Joint58.gram_entry
#print axioms Joint58.convex_step
#print axioms Joint58.all_lags
#print axioms Joint58.word_union
#print axioms Joint58.common_hit
#print axioms Joint58.field_gram
#print axioms Joint58.optimal_contraction
#print axioms Joint58.attained_distance
#print axioms Joint58.optimal_unitary
#print axioms Joint58.stable_min
#print axioms Joint58.rotation_window
#print axioms Joint58.edge_closed
#print axioms Joint58.swap_compare
#print axioms Joint58.bias_norm
#print axioms Joint58.signed_gap
#print axioms Joint58.distance_expand
#print axioms Joint58.count_split
#print axioms Joint58.poly_margin
#print axioms Joint58.contour_factor
#print axioms Joint58.spectral_rate
