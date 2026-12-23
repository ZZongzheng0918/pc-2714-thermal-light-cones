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

/- Auxiliary inequalities for research note 60. -/
noncomputable section
namespace Joint60

theorem record_lower (A S n T c : ℝ)
    (ht : 0 < T) (hn : 0 < n)
    (hA : A ≤ n) (ha : 0 ≤ A) (h : c*n^2*S ≤ A^2*T) : c*S ≤ T := by
  have aux : A^2 ≤ n^2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_right aux ht.le
  apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  nlinarith only [hp, h]

theorem record_speed (G S V : ℝ) (hS : 0 < S) (h : V*S = G)
    (d : ℝ) (hd : S*d = G/2) : d = V/2 := by
  apply mul_left_cancel₀ hS.ne'
  linarith

theorem averaged_test (v a b : ℝ)
    (ha : |a| ≤ v/12) (hb : |b| ≤ v/12) :
    v/3 ≤ v/2-a-b := by
  linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]

theorem deletion_cost (u v r : ℝ) (hr : 0 < r)
    (hu : |u| ≤ r^4) (hv : |v| ≤ 1/r^3) :
    |u*v| ≤ r := by
  rw [abs_mul]
  have h := mul_le_mul hu hv (abs_nonneg v) (by positivity)
  apply h.trans
  apply le_of_eq
  field_simp

theorem odd_test (q t a : ℝ) :
    (q-t)*a/2 = (q*a+t*(-a))/2 := by ring

theorem center_phase (S u r ω : ℝ) :
    (S*(u+r)-1/2)*ω = S*u*ω+(S*r-1/2)*ω := by ring

theorem reflection_identity {A : Type*} [Ring A]
    (u v c d : A) (h : u*v = 1) :
    -(u*(v*c-d*u)*v) = u*d-c*v := by
  calc
    _ = -(u*v)*c*v+u*d*(u*v) := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem fejer_real (x : ℝ) (h : 1+2*x ≤ 1/2) : x ≤ -1/4 := by linarith

theorem disk_shrink (x y t : ℝ)
    (h : x ≤ -1/4) (ht : 0 ≤ t) (hb : t*(x^2+y^2) ≤ 1/4) :
    (1+t*x)^2+(t*y)^2 ≤ 1-t/4 := by
  nlinarith [mul_le_mul_of_nonneg_left h ht, mul_le_mul_of_nonneg_left hb ht]

theorem cube_gap (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (x+y)^3-x^3 := by
  nlinarith [show 0 ≤ x^2*y by positivity, show 0 ≤ x*y^2 by positivity,
             show 0 ≤ y^3 by positivity]

theorem reversed_average (a v z : ℝ) (ha : v/3 ≤ a)
    (h : |a+z| ≤ v/12) : z ≤ -v/4 := by
  linarith [(abs_le.mp h).2]

theorem probability_sign (z p v : ℝ) (hp : 0 < p)
    (h : z ≤ -v/4) : z/p ≤ -v/(4*p) := by
  field_simp
  linarith

theorem sign_interval (x y t : ℝ) (hx : x ≤ -2*t)
    (hy : |y-x| ≤ t) : y ≤ -t := by
  linarith [(abs_le.mp hy).2]

theorem mass_one (a : ℝ) : (1+a)-a=1 := by ring

theorem tv_budget (k : ℝ) (hk : 1 ≤ k) :
    |1+(k-1)/2|+|-( (k-1)/2 )| = k := by
  rw [abs_of_nonneg (by linarith : 0 ≤ 1+(k-1)/2), abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ (k-1)/2)]
  ring

theorem variation (s t m a : ℝ) (h : m ≤ (1+a)*t-a*s) :
    a*(s-t) ≤ t-m := by linarith

theorem flat_two_sided (s t m k c : ℝ) (hk : 1 < k)
    (hs : s-m ≤ c) (ht : t-m ≤ c)
    (h₁ : m ≤ (1+(k-1)/2)*t-(k-1)/2*s)
    (h₂ : m ≤ (1+(k-1)/2)*s-(k-1)/2*t) :
    |s-t| ≤ 2*c/(k-1) := by
  rw [abs_le]
  constructor
  · rw [neg_le, le_div_iff₀ (by linarith : 0 < k-1)]
    linarith
  · rw [le_div_iff₀ (by linarith : 0 < k-1)]
    linarith

theorem scalar_optimizer (K a : ℝ) (hK : 0 < K) (ha : 2*a = K-1) :
    1+a-a*(1+1/K) = (K+1)/(2*K) := by
  field_simp
  linarith

theorem four_classes (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

theorem pair_cost (a b : ℝ) : 2*|a*b| ≤ a^2+b^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]

theorem bands_offset (a b c R : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R)
    (hc : |c| ≤ R) : |a+b+c| ≤ 3*R := by
  apply le_trans (abs_add_le _ _)
  linarith [abs_add_le a b]

theorem positive_rectangle (x y v e : ℝ) (hv : 0 ≤ v)
    (hx : v/4 ≤ x) (hy : v/4 ≤ y) (he : |e| ≤ v^2/32) :
    v^2/32 ≤ x*y-e := by
  nlinarith [mul_le_mul hx hy (by linarith) (by linarith), (abs_le.mp he).2]

theorem negative_rectangle (x y v a e : ℝ) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (hx : v/4 ≤ x) (hy : y ≤ -a) (he : |e| ≤ v*a/8) :
    x*y-e ≤ -(v*a)/8 := by
  nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ x by linarith),
    mul_le_mul_of_nonneg_right hx ha, (abs_le.mp he).1]

theorem projected_sum (u p b err : ℝ) (h : |u-p| ≤ err) :
    |u-b-p| ≤ err+|b| := by
  rw [show u-b-p=u-p-b by ring]
  exact le_trans (abs_sub _ _) (by linarith)

theorem projected_budget (k M c P : ℝ) (hM : 0 < M) (hc : 0 < c)
    (hk : k ≤ P^2/(16*c^2*M)) :
    c^2*k*M ≤ P^2/16 := by
  rw [le_div_iff₀ (by positivity)] at hk
  linarith

theorem projected_lower (t p a b : ℝ)
    (h : |t-p| ≤ a+b) (ha : a ≤ p/4) (hb : b ≤ p/4) :
    p/2 ≤ t := by linarith [(abs_le.mp h).1]

theorem tail_dual (p q t c : ℝ) (hc : 0 < c) (h : p/2 ≤ t)
    (hq : t ≤ c*q) : p/(2*c) ≤ q := by
  apply (div_le_iff₀ (by positivity : 0 < 2*c)).mpr
  linarith

theorem second_tail (p M t q : ℝ) (hp : 0 ≤ p) (hm : 0 < M)
    (ht : p/4 ≤ t) (h : t^2 ≤ M*q) : p^2/(16*M) ≤ q := by
  apply (div_le_iff₀ (by positivity : 0 < 16*M)).mpr
  nlinarith

theorem power_improvement (p M : ℝ) (hm : 0 < M) (hp : M ≤ p) :
    p ≤ p^2/M := by
  rw [le_div_iff₀ hm]
  nlinarith

theorem lag_triangle (x y z h : ℝ) (hx : |x| ≤ h)
    (hy : |y| ≤ h/2) (hz : |z| ≤ h/2) : |x+y-z| ≤ 2*h := by
  apply le_trans (abs_sub _ _)
  linarith [abs_add_le x y]

theorem support_budget (x r d : ℝ) (hx : |x| ≤ r)
    (hr : r ≤ d/2) : |x|+r ≤ d := by linarith

theorem delay_amplification (a : ℝ) (ha : 1 ≤ a) :
    a^3/a^4 = 1/a := by
  have h : 0 < a := by linarith
  field_simp

theorem rank_alternative (V M P η : ℝ) (h : η*V^2 < M) (hp : M ≤ P) :
    η*V^2 < P := by linarith

theorem sum_residuals {ι : Type*} (s : Finset ι) (p m : ι → ℝ)
    (h : ∀ i ∈ s, m i ≤ p i) :
    (∑ i ∈ s, m i) ≤ ∑ i ∈ s, p i := by
  exact Finset.sum_le_sum h

theorem delayed_budget {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∑ i ∈ s, w i = 1)
    (a : ℝ) (hmin : ∀ i ∈ s, a ≤ f i) :
    a ≤ ∑ i ∈ s, w i * f i := by
  calc
    a = (∑ i ∈ s, w i)*a := by rw [h, one_mul]
    _ = ∑ i ∈ s, w i*a := by rw [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hmin i hi) (hw i hi))

theorem tail_rectangle (left right main err c : ℝ)
    (h : left = main+right) (hr : |right| ≤ err) (hm : main ≤ -2*c)
    (he : err ≤ c) : left ≤ -c := by
  linarith [(abs_le.mp hr).2]

theorem growth_obstruction (p v c : ℝ) (hp : 0 < p) (hc : 0 < c)
    (h : c*p ≤ v) (hsmall : v ≤ c*p/2) : False := by
  linarith [mul_pos hc hp]

theorem lattice_balance (w c D h : ℝ) (hd : 0 < D)
    (hb : w*c + 2*D*h = 0) : h = -(w/(2*D))*c := by
  field_simp
  linarith

theorem exact_pair (a b y c : ℝ) (hy : y = -c*b) :
    a*y = -c*(a*b) := by rw [hy]; ring

theorem retained_pairs (total near small lower : ℝ)
    (h : lower ≤ total) (hn : near ≤ lower/4) (hs : small ≤ lower/4) :
    lower/2 ≤ total-near-small := by linarith

theorem simultaneous_count (n c a V s : ℝ) (hc : 0 < c)
    (ha : 0 ≤ a) (hs : a*V^2 ≤ s) (h : s^2 ≤ n*c) :
    a^2*V^4/c ≤ n := by
  rw [div_le_iff₀ hc]
  have hf : (a*V^2)^2 ≤ s^2 := by
    have hr : 0 ≤ a*V^2 := by positivity
    nlinarith
  nlinarith only [hf, h]

end Joint60
end

#print axioms Joint60.record_lower
#print axioms Joint60.record_speed
#print axioms Joint60.averaged_test
#print axioms Joint60.deletion_cost
#print axioms Joint60.odd_test
#print axioms Joint60.center_phase
#print axioms Joint60.reflection_identity
#print axioms Joint60.fejer_real
#print axioms Joint60.disk_shrink
#print axioms Joint60.cube_gap
#print axioms Joint60.reversed_average
#print axioms Joint60.probability_sign
#print axioms Joint60.sign_interval
#print axioms Joint60.mass_one
#print axioms Joint60.tv_budget
#print axioms Joint60.variation
#print axioms Joint60.flat_two_sided
#print axioms Joint60.scalar_optimizer
#print axioms Joint60.four_classes
#print axioms Joint60.pair_cost
#print axioms Joint60.bands_offset
#print axioms Joint60.positive_rectangle
#print axioms Joint60.negative_rectangle
#print axioms Joint60.projected_sum
#print axioms Joint60.projected_budget
#print axioms Joint60.projected_lower
#print axioms Joint60.tail_dual
#print axioms Joint60.second_tail
#print axioms Joint60.power_improvement
#print axioms Joint60.lag_triangle
#print axioms Joint60.support_budget
#print axioms Joint60.delay_amplification
#print axioms Joint60.rank_alternative
#print axioms Joint60.sum_residuals
#print axioms Joint60.delayed_budget
#print axioms Joint60.tail_rectangle
#print axioms Joint60.growth_obstruction
#print axioms Joint60.lattice_balance
#print axioms Joint60.exact_pair
#print axioms Joint60.retained_pairs
#print axioms Joint60.simultaneous_count
