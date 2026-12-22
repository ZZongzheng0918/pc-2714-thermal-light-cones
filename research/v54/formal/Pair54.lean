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

/- Auxiliary results for note 54. -/
noncomputable section
namespace Joint54
open Finset

theorem tensor_sum (n : ℕ) (a b : ℕ → ℝ) :
    (∑ i ∈ range n, ∑ j ∈ range n, a i * b j) =
    (∑ i ∈ range n, a i) * (∑ j ∈ range n, b j) := by
  rw [sum_mul]
  exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm

theorem kernel_sum (n : ℕ) (a t : ℕ → ℝ) :
    (∑ i ∈ range n, ∑ j ∈ range n, (a i-a j)^2*t i*t j) =
    2*((∑ i ∈ range n, a i^2*t i)*(∑ j ∈ range n, t j) -
      (∑ i ∈ range n, a i*t i)^2) := by
  let b := fun i => a i ^ 2 * t i
  let c := fun i => a i * t i
  have h : ∀ i j, (a i-a j)^2*t i*t j =
      b i*t j + t i*b j - 2*(c i*c j) := by
    intro i j
    dsimp [b,c]
    ring
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp_rw [← sum_mul]
  dsimp [b,c]
  ring

theorem centered_kernel (n : ℕ) (a t : ℕ → ℝ)
    (h : ∑ i ∈ range n, t i = 0) :
    (∑ i ∈ range n, a i*t i)^2 =
      -(∑ i ∈ range n, ∑ j ∈ range n, (a i-a j)^2*t i*t j) / 2 := by
  rw [kernel_sum, h]
  ring

theorem kernel_complex (x y a b c d : ℝ) :
    ((x*a-y*b)^2+(x*b+y*a)^2 + (x*c-y*d)^2+(x*d+y*c)^2) =
      (x^2+y^2)*(a^2+b^2+c^2+d^2) := by ring

theorem two_phases (a b c d u v : ℝ) :
    ((u*(a*c+b*d)-v*(a*d-b*c)) + (u*(a*c+b*d)+v*(a*d-b*c)))/2 =
       u*(a*c+b*d) := by ring

theorem distinct_detuning (x y a s : ℝ) :
    s*(x-a)-s*(y-a)=s*(x-y) := by ring

theorem shifted_slot (x y u p s : ℝ) :
    s*y-u-p = s*(y-x) + (s*x-u-(1-p)) + 1-2*p := by ring

theorem joint_bound (d p f l e : ℝ)
    (h : d ≤ p + f + e) (k : d ≤ p + l + e) :
    d ≤ p + min f l + e := by
  rcases le_total f l with hf | hl
  · rwa [min_eq_left hf]
  · rwa [min_eq_right hl]

theorem orthogonal_balance (sum innerPower innerCross outerCross : ℝ)
    (hs : sum = innerPower + innerCross) (ho : innerCross + outerCross = 0) :
    sum = innerPower - outerCross := by linarith

theorem leakage_ratio (a b x : ℝ) (h : b ≠ 0) :
    x - x*a/b = x*(1-a/b) := by field_simp

theorem projection_cut {S : Type*} [Ring S] (p v z : S)
    (h : p*v = v) (g : p*z = z) :
    (v-p*v)*z + v*(z-p*z) = 0 := by rw [h,g]; noncomm_ring

theorem subtract_tail {S : Type*} [Ring S] (p u : S) (h : p*p=p) :
    p*(u-p*u)=0 := by rw [mul_sub, ← mul_assoc, h, sub_self]

theorem projection_pair {S : Type*} [Ring S] (p y t : S)
    (h : p*y=0) : (p*t-t*p)*y = p*(t*y) := by
  rw [sub_mul, mul_assoc t, h, mul_zero, sub_zero, mul_assoc]

theorem phase_pair {S : Type*} [Ring S] (v w r x : S)
    (h : w*v = 1) :
    w*(v*r*w)*(v*x) = r*x := by
  calc
    _ = (w*v)*r*(w*v)*x := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem trace_split (m r z a b : ℝ)
    (h : m = a + b) (hu : a ≤ r*z) (hv : b ≤ z) :
    m ≤ (r+1)*z := by linarith

theorem tail_min (n : ℕ) (x : ℕ → ℝ) (b : ℝ) :
    (∑ i ∈ range n, min b (x i)) =
      ∑ i ∈ range n, if b ≤ x i then b else x i := by
  apply sum_congr rfl
  intro i _
  split_ifs with h
  · exact min_eq_left h
  · exact min_eq_right (le_of_not_ge h)

theorem tail_choice (n : ℕ) (x : ℕ → ℝ) (b t : ℝ)
    (h : ∀ y : ℕ → ℝ, (∀ i, y i = b ∨ y i = x i) →
       t ≤ ∑ i ∈ range n, y i) : t ≤ ∑ i ∈ range n, min b (x i) := by
  apply h
  intro i
  rcases le_total b (x i) with h | h
  · exact Or.inl (min_eq_left h)
  · exact Or.inr (min_eq_right h)

theorem summation_parts (n : ℕ) (w T : ℕ → ℝ) :
    (∑ i ∈ range n, w i*(T i-T (i+1))) =
      w 0*T 0 - w n*T n + ∑ i ∈ range n, (w (i+1)-w i)*T (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

theorem geometric_cap (n : ℕ) (s : ℕ → ℝ)
    (h : ∀ i, 2*s (i+1) = s i) :
    (∑ i ∈ range n, s i) = 2*(s 0-s n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    linarith [h n]

theorem example_exterior (m c : ℝ) (h : m ≠ 0) :
    -(m*(m-1)*(-1/m)*c) = (m-1)*c := by field_simp

theorem example_fraction (m a : ℝ) (hm : 1 < m) (ha : 0 < a) :
    0 < (a/(1+a))*(1-1/m) := by
  have hp : 0 < m := by linarith
  have k : 1/m < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  exact mul_pos (by positivity) (by linarith)


theorem prior_block_bound (p b : ℕ → ℕ → ℝ) (A D : ℝ) (hD : 0 ≤ D)
    (start : ∀ k, p 0 k ≤ b 0 k)
    (step : ∀ j k, p (j+1) k ≤ A + D * ∑ i ∈ range k, p j i)
    (major : ∀ j k, A + D * (∑ i ∈ range k, b j i) ≤ b (j+1) k) :
    ∀ j k, p j k ≤ b j k := by
  intro j
  induction j with
  | zero => exact start
  | succ j ih =>
    intro k
    exact (step j k).trans ((add_le_add_right
      (mul_le_mul_of_nonneg_left (sum_le_sum (s := range k)
        (fun i _ => ih i)) hD) A).trans (major j k))

theorem directed_increments (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (a (i+1) - a i) = a n - a 0 := by
  rw [sum_range_sub]

theorem signed_removal (n : ℕ) (v small : ℕ → ℝ) (h c : ℝ)
    (full : h ≤ ∑ i ∈ range n, v i)
    (removed : ∀ i, small i ≤ c) :
    h - (n:ℝ)*c ≤ ∑ i ∈ range n, (v i-small i) := by
  have b : ∑ i ∈ range n, small i ≤ ∑ _i ∈ range n, c :=
    sum_le_sum fun i _ => removed i
  simp at b
  rw [sum_sub_distrib]
  exact sub_le_sub full b

theorem before_after {S : Type*} [Ring S] (l v u : S)
    (hv : v*u=1) : v*l*u-l = v*(l*u-u*l) := by
  rw [mul_sub, ← mul_assoc v u l, hv, one_mul, mul_assoc]

theorem commutator_steps {S : Type*} [Ring S] (a v u : S) :
    a*(v*u)-(v*u)*a = (a*v-v*a)*u + v*(a*u-u*a) := by noncomm_ring

theorem three_costs (D c d p : ℝ) (h : D ≤ c + d)
    (b : d ≤ p / 2) (r : p ≤ D) : p ≤ 2*c := by linarith

end Joint54
end

#print axioms Joint54.tensor_sum
#print axioms Joint54.kernel_sum
#print axioms Joint54.centered_kernel
#print axioms Joint54.kernel_complex
#print axioms Joint54.two_phases
#print axioms Joint54.distinct_detuning
#print axioms Joint54.shifted_slot
#print axioms Joint54.joint_bound
#print axioms Joint54.orthogonal_balance
#print axioms Joint54.leakage_ratio
#print axioms Joint54.projection_cut
#print axioms Joint54.subtract_tail
#print axioms Joint54.projection_pair
#print axioms Joint54.phase_pair
#print axioms Joint54.trace_split
#print axioms Joint54.tail_min
#print axioms Joint54.tail_choice
#print axioms Joint54.summation_parts
#print axioms Joint54.geometric_cap
#print axioms Joint54.example_exterior
#print axioms Joint54.example_fraction
#print axioms Joint54.prior_block_bound
#print axioms Joint54.directed_increments
#print axioms Joint54.signed_removal
#print axioms Joint54.before_after
#print axioms Joint54.commutator_steps
#print axioms Joint54.three_costs
