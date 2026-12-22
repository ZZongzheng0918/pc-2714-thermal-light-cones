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

/- Auxiliary lemmas for the signed dyadic currents of note 52. -/
noncomputable section
namespace Joint52
open Finset

theorem weighted_square {ι : Type*} (I : Finset ι) (w x : ι → ℝ)
    (h : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * x i)^2 ≤ (∑ i ∈ I, w i)*(∑ i ∈ I, w i*x i^2) := by
  let s := ∑ i ∈ I, w i
  let m := ∑ i ∈ I, w i * x i
  have hs : 0 ≤ s := sum_nonneg h
  by_cases u : s = 0
  · have z : ∀ i ∈ I, w i = 0 := (sum_eq_zero_iff_of_nonneg h).mp u
    have a : (∑ i ∈ I, w i * x i) = 0 := sum_eq_zero fun i hi => by rw [z i hi, zero_mul]
    change _ ≤ s * _
    rw [u,a]
    simp
  have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm u)
  have a : 0 ≤ ∑ i ∈ I, w i * (s*x i-m)^2 :=
    sum_nonneg fun i hi => mul_nonneg (h i hi) (sq_nonneg _)
  have b : (∑ i ∈ I, w i * (s*x i-m)^2) =
      s^2 * (∑ i ∈ I, w i*x i^2) - 2*s*m*(∑ i ∈ I, w i*x i) +
          m^2*(∑ i ∈ I, w i) := by
    calc
      _ = ∑ i ∈ I, (s^2*(w i*x i^2) - (2*s*m)*(w i*x i) + m^2*w i) :=
          sum_congr rfl fun i hi => by ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  rw [b] at a
  change 0 ≤ s^2 * _ - 2*s*m*m + m^2*s at a
  change m^2 ≤ s * _
  apply le_of_mul_le_mul_left _ hs'
  linarith

theorem schur_row {ι : Type*} (I : Finset ι) (w x : ι → ℝ) (C : ℝ)
    (h : ∀ i ∈ I, 0 ≤ w i) (k : ∑ i ∈ I, w i ≤ C) :
    (∑ i ∈ I, w i*x i)^2 ≤ C * ∑ i ∈ I, w i*x i^2 :=
  le_trans (weighted_square I w x h) (mul_le_mul_of_nonneg_right k
    (sum_nonneg fun i hi => mul_nonneg (h i hi) (sq_nonneg _)))

theorem schur {ι κ : Type*} (I : Finset ι) (J : Finset κ) (w : ι → κ → ℝ)
    (x : κ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ w i j)
    (r : ∀ i ∈ I, (∑ j ∈ J, w i j) ≤ C)
    (c : ∀ j ∈ J, (∑ i ∈ I, w i j) ≤ C) :
    ∑ i ∈ I, (∑ j ∈ J, w i j*x j)^2 ≤ C^2 * ∑ j ∈ J, x j^2 := by
  calc
    _ ≤ ∑ i ∈ I, C * ∑ j ∈ J, w i j*x j^2 :=
      sum_le_sum fun i hi => schur_row J (w i) x C (h i hi) (r i hi)
    _ = C * ∑ j ∈ J, (∑ i ∈ I, w i j)*x j^2 := by
      rw [← mul_sum, sum_comm]
      congr 1
      exact sum_congr rfl fun j hj => (sum_mul I _ _).symm
    _ ≤ C * ∑ j ∈ J, C * x j^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j hj =>
         mul_le_mul_of_nonneg_right (c j hj) (sq_nonneg _)) hc
    _ = _ := by rw [← mul_sum]; ring

theorem grid_error {R : Type*} [Ring R] (p q : R)
    (hp : p*p=p) (hq : q*q=q) :
    p-q=(p-q)*(p-q)-(1-p)*q-q*(1-p) := by
  have a : (p-q)*(p-q) = p*p-p*q-q*p+q*q := by noncomm_ring
  rw [a,hp,hq]
  noncomm_ring

theorem source_error {R : Type*} [Ring R] (p q : R) :
    (p-q)-p*(1-q) = -(1-p)*q := by noncomm_ring

theorem cut_lower {R : Type*} [Ring R] (p l q : R) :
    p*(1-l)*q=p*q-p*l*q := by noncomm_ring

theorem receiver_motion {R : Type*} [Ring R] (p q u v : R) :
    p*u*v = p*u*q*v+p*u*(1-q)*v := by noncomm_ring

theorem three_gaps {R : Type*} [Ring R] (z u p q x : R) :
    z*u*x=z*u*(1-p)*x+z*q*u*p*x+z*(1-q)*u*p*x := by noncomm_ring

theorem two_signs {R : Type*} [Ring R] (u v a b x : R) :
    (v*a-b*u)*x = v*(a*x)-b*(u*x) := by noncomm_ring

theorem retained_difference {R : Type*} [Ring R] (p a : R) :
    a-(1-p)*a*(1-p)=p*a+(1-p)*a*p := by noncomm_ring

theorem two_fields {R : Type*} [Ring R] (a b c x y : R) :
    y*a*x-(y-b)*a*(x-c)=b*a*x+(y-b)*a*c := by noncomm_ring

theorem optimal_pair (x z : ℝ) :
    z*(x-z)=x^2/4-(z-x/2)^2 := by ring

theorem support_cost (x z p b : ℝ) (unit : x^2 ≤ 1)
    (hp : b*p ≤ z*(x-z)) : b*p ≤ 1/4 := by
  rw [optimal_pair] at hp
  linarith [sq_nonneg (z-x/2)]

theorem projected_cost (x p b : ℝ) (hx : x ≤ 1/4) (h : b*p ≤ x)
    (hp : 0 ≤ b*p) : (b*p)^2 ≤ 1/16 := by
  nlinarith

theorem variation_step (x y : ℝ) (h : 0 ≤ x*(y-x)) :
    (y-x)^2 ≤ y^2-x^2 := by linarith

theorem nested_variation (n : ℕ) (cost diff : ℕ → ℝ)
    (h : ∀ i < n, diff i^2 ≤ cost (i+1)-cost i) :
    ∑ i ∈ range n, diff i^2 ≤ cost n-cost 0 := by
  have a : ∑ i ∈ range n, diff i^2 ≤ ∑ i ∈ range n, (cost (i+1)-cost i) :=
    sum_le_sum fun i hi => h i (mem_range.mp hi)
  rw [sum_range_sub] at a
  exact a

theorem common_input {R : Type*} [Ring R] (a u x y : R) :
    a*u*(x+y)=a*u*x+a*u*y := by noncomm_ring

theorem variance_two (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  linarith [sq_nonneg (a-b)]

theorem positive_sum {ι : Type*} (I : Finset ι) (w : ι → ℝ) (M : ℝ)
    (h : ∀ i ∈ I, 0 ≤ w i) (u : ℝ) (hu : u^2 ≤ M) :
    ∑ i ∈ I, w i * u^2 ≤ (∑ i ∈ I, w i) * M := by
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_left hu (sum_nonneg h)

theorem dyadic_cost :
    1-72*((1:ℝ)/256) > 1/2 := by norm_num

theorem time_power :
    1+((1:ℝ)/1024) < 1+1/256 := by norm_num

theorem integrated_schur {ι κ τ : Type*} (I : Finset ι) (J : Finset κ) (T : Finset τ)
    (w : ι → κ → ℝ) (x : τ → κ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ w i j)
    (r : ∀ i ∈ I, (∑ j ∈ J, w i j) ≤ C)
    (c : ∀ j ∈ J, (∑ i ∈ I, w i j) ≤ C) :
    ∑ t ∈ T, ∑ i ∈ I, (∑ j ∈ J, w i j*x t j)^2 ≤
       C^2 * ∑ t ∈ T, ∑ j ∈ J, x t j^2 := by
  rw [mul_sum]
  exact sum_le_sum fun t ht => schur I J w (x t) C hc h r c

theorem time_change {ι τ : Type*} (I : Finset ι) (T : Finset τ)
    (x y : ι → τ → ℝ) (h : ∀ i ∈ I, ∑ t ∈ T, x i t ≤ ∑ t ∈ T, y i t) :
    ∑ t ∈ T, ∑ i ∈ I, x i t ≤ ∑ t ∈ T, ∑ i ∈ I, y i t := by
  rw [sum_comm, sum_comm (s := T)]
  exact sum_le_sum h

theorem lagged_field {ι : Type*} (I : Finset ι) (x y w : ι → ℝ) :
    ∑ i ∈ I, w i*(x i-y i) =
      (∑ i ∈ I, w i*x i) - ∑ i ∈ I, w i*y i := by
  simp only [mul_sub,sum_sub_distrib]

theorem two_slot_removal (x y a b r s : ℝ) :
    (y*r*x+x*s*y)/2-(y*r*(x-a)+x*s*(y-b))/2=(y*r*a+x*s*b)/2 := by ring

theorem shell_envelope (a b e : ℝ) (hb : b^2 ≤ a)
    (he : e^2 ≤ a) : (b+e)^2 ≤ 4*a := by
  linarith [variance_two b e]

theorem star_two_blocks {R : Type*} [Ring R] (a u p : R)
    (h : u*p=1) : (a*u-u*a)*p=a-u*a*p := by
  rw [sub_mul, mul_assoc a, h, mul_one]

theorem indicator_price (B e u v : ℝ) (h : u ≤ B*e) (k : v ≤ B*e) :
    u+v ≤ 2*B*e := by linarith

theorem band_summation {ι : Type*} (I : Finset ι) (a b e : ι → ℝ)
    (h : ∀ i ∈ I, |a i-b i| ≤ e i) :
    ∑ i ∈ I, |a i-b i| ≤ ∑ i ∈ I, e i :=
  sum_le_sum h

theorem square_two_sum {ι : Type*} (I : Finset ι) (a b y : ι → ℝ)
    (h : ∀ i ∈ I, 0 ≤ y i) (k : ∀ i ∈ I, y i ≤ a i+b i) :
    ∑ i ∈ I, y i^2 ≤ 2*((∑ i ∈ I, a i^2)+(∑ i ∈ I, b i^2)) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum ?_
  intro i hi
  apply le_trans _ (variance_two (a i) (b i))
  have l := k i hi
  have q := h i hi
  nlinarith

theorem triangular_estimate {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (w : ι → κ → ℝ) (x : κ → ℝ) (b y : ι → ℝ) (C E : ℝ) (hc : 0 ≤ C)
    (h : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ w i j)
    (r : ∀ i ∈ I, (∑ j ∈ J, w i j) ≤ C)
    (c : ∀ j ∈ J, (∑ i ∈ I, w i j) ≤ C)
    (u : ∑ i ∈ I, b i^2 ≤ E * ∑ j ∈ J, x j^2)
    (v : ∀ i ∈ I, 0 ≤ y i)
    (k : ∀ i ∈ I, y i ≤ (∑ j ∈ J, w i j * x j) + b i) :
    ∑ i ∈ I, y i^2 ≤ 2*(C^2+E)*(∑ j ∈ J, x j^2) := by
  have q := square_two_sum I (fun i => ∑ j ∈ J, w i j*x j) b y v k
  have z := schur I J w x C hc h r c
  linarith

theorem signed_polarization (a b : ℝ) :
    (a+b)^2-(a-b)^2=4*a*b := by ring



theorem resolvent_budget {S : Type*} [Ring S] (r s ri si : S)
    (hr : r * ri = 1) (hs : s * si = 1) (ht : si * s = 1) :
    r * (ri - si) * r + (s-r) * si * (s-r) = s-r := by
  calc
    _ = (r*ri)*r - r*si*r + (s*si)*s - (s*si)*r - r*(si*s) + r*si*r := by noncomm_ring
    _ = s-r := by rw [hr, hs, ht]; noncomm_ring

theorem matched_mass (p x y : ℝ) (hp : 2 * |p| ≤ x + y) :
    2 * p^2 ≤ x^2 + y^2 := by
  have h1 : 0 ≤ 2 * |p| := by positivity
  have h2 := mul_self_le_mul_self h1 hp
  nlinarith [sq_nonneg (x-y), sq_abs p]


end Joint52
end

#print axioms Joint52.weighted_square
#print axioms Joint52.schur_row
#print axioms Joint52.schur
#print axioms Joint52.grid_error
#print axioms Joint52.source_error
#print axioms Joint52.cut_lower
#print axioms Joint52.receiver_motion
#print axioms Joint52.three_gaps
#print axioms Joint52.two_signs
#print axioms Joint52.retained_difference
#print axioms Joint52.two_fields
#print axioms Joint52.optimal_pair
#print axioms Joint52.support_cost
#print axioms Joint52.projected_cost
#print axioms Joint52.variation_step
#print axioms Joint52.nested_variation
#print axioms Joint52.common_input
#print axioms Joint52.variance_two
#print axioms Joint52.positive_sum
#print axioms Joint52.dyadic_cost
#print axioms Joint52.time_power
#print axioms Joint52.integrated_schur
#print axioms Joint52.time_change
#print axioms Joint52.lagged_field
#print axioms Joint52.two_slot_removal
#print axioms Joint52.shell_envelope
#print axioms Joint52.star_two_blocks
#print axioms Joint52.indicator_price
#print axioms Joint52.band_summation
#print axioms Joint52.square_two_sum
#print axioms Joint52.triangular_estimate
#print axioms Joint52.signed_polarization
#print axioms Joint52.resolvent_budget
#print axioms Joint52.matched_mass
