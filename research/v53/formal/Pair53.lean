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

/- Auxiliary results for note 53. -/
noncomputable section
namespace Joint53
open Finset

theorem resolvent_budget {S : Type*} [Ring S] (r s ri si : S)
    (hr : r * ri = 1) (hs : s * si = 1) (ht : si * s = 1) :
    r * (ri - si) * r + (s-r) * si * (s-r) = s-r := by
  calc
    _ = (r*ri)*r - r*si*r + (s*si)*s - (s*si)*r - r*(si*s) + r*si*r := by noncomm_ring
    _ = s-r := by rw [hr, hs, ht]; noncomm_ring

theorem four_increment (u : ℕ → ℝ) (i : ℕ) :
    u (i+4)-u i = (u (i+1)-u i) + (u (i+2)-u (i+1)) +
                    (u (i+3)-u (i+2)) + (u (i+4)-u (i+3)) := by ring

theorem four_telescope (u : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (u (i+4) - u i) =
    (u n + u (n+1) + u (n+2) + u (n+3)) - (u 0 + u 1 + u 2 + u 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [Nat.add_assoc]
    ring

theorem four_budget (u t : ℕ → ℝ) (n : ℕ)
    (lo : ∀ i, 0 ≤ u i) (hi : ∀ i, u i ≤ 1)
    (cost : ∀ i, t i ^ 2 ≤ u (i+4) - u i) :
    ∑ i ∈ range n, t i ^ 2 ≤ 4 := by
  have b : ∑ i ∈ range n, t i ^ 2 ≤ ∑ i ∈ range n, (u (i+4) - u i) :=
    sum_le_sum fun i _ => cost i
  rw [four_telescope] at b
  linarith [lo 0,lo 1,lo 2,lo 3,hi n,hi (n+1),hi (n+2),hi (n+3)]

theorem matched_total (u m : ℕ → ℝ) (a : ℝ) (n : ℕ)
    (lo : 0 ≤ u 0) (hi : u n ≤ 1)
    (cost : ∀ i, a * m i^2 ≤ u (i+1) - u i) :
    a * (∑ i ∈ range n, m i^2) ≤ 1 := by
  rw [mul_sum]
  have h : (∑ i ∈ range n, a*m i^2) ≤ ∑ i ∈ range n, (u (i+1) - u i) :=
    sum_le_sum fun i _ => cost i
  rw [sum_range_sub] at h
  linarith

theorem band_pair (n : ℕ) (t z : ℕ → ℝ)
    (ht : ∑ i ∈ range n, t i ^ 2 ≤ 4) :
    (∑ i ∈ range n, t i * z i)^2 ≤ 4*(∑ i ∈ range n, z i^2) := by
  set p := ∑ i ∈ range n, t i * z i with hp
  have b : 0 ≤ ∑ i ∈ range n, (p^2*t i^2 - 8*p*(t i*z i) + 16*z i^2) := by
    apply sum_nonneg
    intro i _
    nlinarith [sq_nonneg (p*t i - 4*z i)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← hp] at b
  nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg p)]

theorem remove_test {S : Type*} [Ring S] (a b r : S) :
    r - (b - a) * r = a*r + (1-b)*r := by noncomm_ring

theorem commutator_rule {S : Type*} [Ring S] (l p q : S) :
    l*(p*q) - (p*q)*l = (l*p-p*l)*q + p*(l*q-q*l) := by noncomm_ring

theorem inverse_rule {S : Type*} [Ring S] (l g u : S)
    (a : g*u=1) (b : u*g=1) :
    l*u-u*l = -(u*(l*g-g*l)*u) := by
  calc
    _ = -(u*l*(g*u) - (u*g)*l*u) := by rw [a,b]; noncomm_ring
    _ = _ := by noncomm_ring

theorem cut_pair {S : Type*} [Ring S] (l r v : S) :
    v = (1-l)*v + l*v*r + l*v*(1-r) := by noncomm_ring

theorem inverse_difference {S : Type*} [Ring S] (a b x y : S)
    (h : y*b=1) (g : a*x=1) :
    y-x = y*(a-b)*x := by
  calc
    _ = y*(a*x)-(y*b)*x := by rw [h,g]; noncomm_ring
    _ = _ := by noncomm_ring

theorem thermal_center {S : Type*} [Ring S] (a b t : S) :
    a*b - t = (a-1)*b + (b-t) := by noncomm_ring

theorem split_error (x y r : ℝ) :
    x*y-r^2 = (x-r)*y+r*(y-r) := by ring

theorem match_cutoff (v a eps m : ℝ)
    (ha : 0 < a) (h : m ≤ eps^2*v^2*a) :
    m/a ≤ (eps*v)^2 := by
  rw [div_le_iff₀ ha]
  nlinarith

theorem near_cost (h d u p : ℝ) (hh : 0 ≤ h)
    (hu : u ≤ p/d) : h*u ≤ h*p/d := by
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hu hh

theorem time_pair {S : Type*} [Ring S] (v w r x : S)
    (h : w*v = 1) :
    w*(v*r*w)*(v*x) = r*x := by
  calc
    _ = (w*v)*r*(w*v)*x := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem width_ratio (a b d : ℝ) (h : 16*d ≤ b) (k : a ≤ -(3/4)*b) :
    a+10*d ≤ -b/8 := by linarith

theorem distance_cost (d h : ℝ) (l : 100*h ≤ d) (p : 0 ≤ d) :
    d/4-9*h ≥ d/8 := by linarith

theorem compare_bound (cost loss v : ℝ)
    (h : v ≤ cost + loss) (l : loss ≤ v/4) : 3*v/4 ≤ cost := by linarith

theorem centered_difference {S : Type*} [Ring S] (v w a : S)
    (h : w*v = 1) :
    w*(w*a*v-v*a*w)*v = w*w*a*(v*v)-a := by
  calc
    _ = w*w*a*(v*v)-w*v*a*(w*v) := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring


theorem outside_sum (total inside outside tail : ℝ)
    (h : total = inside + outside + tail) :
    inside - (-outside) = total - tail := by linarith

theorem joint_bound (d p f l e : ℝ)
    (h : d ≤ p + f + e) (k : d ≤ p + l + e) :
    d ≤ p + min f l + e := by
  rcases le_total f l with hf | hl
  · rwa [min_eq_left hf]
  · rwa [min_eq_right hl]

theorem shell_comm {S : Type*} [Ring S] (q t u : S)
    (h : q*u = 0) : (q*t-t*q)*u = q*t*u := by
  rw [sub_mul, mul_assoc t, h, mul_zero, sub_zero]

theorem power_balance (b p f x r : ℝ)
    (a : b = p + x) (k : x - f = r) : b - p - f = r := by linarith

end Joint53
end

#print axioms Joint53.resolvent_budget
#print axioms Joint53.four_increment
#print axioms Joint53.four_telescope
#print axioms Joint53.four_budget
#print axioms Joint53.matched_total
#print axioms Joint53.band_pair
#print axioms Joint53.remove_test
#print axioms Joint53.commutator_rule
#print axioms Joint53.inverse_rule
#print axioms Joint53.cut_pair
#print axioms Joint53.inverse_difference
#print axioms Joint53.thermal_center
#print axioms Joint53.split_error
#print axioms Joint53.match_cutoff
#print axioms Joint53.near_cost
#print axioms Joint53.time_pair
#print axioms Joint53.width_ratio
#print axioms Joint53.distance_cost
#print axioms Joint53.compare_bound
#print axioms Joint53.centered_difference
#print axioms Joint53.outside_sum
#print axioms Joint53.joint_bound
#print axioms Joint53.shell_comm
#print axioms Joint53.power_balance
