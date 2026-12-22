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

/- Finite identities used in note 46. No spin-chain estimate is asserted. -/

noncomputable section
namespace Joint46

theorem signed_window (i j l a b : ℝ) :
    ((j-l)*a)*b-a*((i-l)*b)=(j-i)*(a*b) := by ring

theorem autocorrelation (s : Finset ℤ) (h : ℤ → ℝ) (i j : ℤ)
    (c : ℝ) (hi : ∑ l ∈ s, h (i-l) ^ 2 = c)
    (hj : ∑ l ∈ s, h (j-l) ^ 2 = c) :
    ∑ l ∈ s, h (i-l)*h (j-l) =
      c - (∑ l ∈ s, (h (i-l)-h (j-l))^2)/2 := by
  have he : ∑ l ∈ s, (h (i-l)-h (j-l))^2 =
      (∑ l ∈ s, h (i-l)^2) + (∑ l ∈ s, h (j-l)^2) -
        2 * ∑ l ∈ s, h (i-l)*h (j-l) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

theorem gram_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → κ → ℝ) (n : κ → ℝ) (d : κ → ℝ) (c : ℝ)
    (h : ∀ j ∈ t, ∑ l ∈ s, f l j = c-d j/2) :
    (∑ l ∈ s, ∑ j ∈ t, f l j * n j) =
      c * (∑ j ∈ t, n j) - (∑ j ∈ t, d j*n j)/2 := by
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_mul, h j hj]
  ring

theorem centered_factor (x y c : ℝ) :
    (x-y)^2 = (x-c)^2+(y-c)^2-2*(x-c)*(y-c) := by ring

theorem second_defect (m a b c : ℝ) :
    (m+1)*(1-c)-2*m*(1-b)+(m-1)*(1-a) = -m*(c-2*b+a)-(c-a) := by
  ring

theorem gram_defect {R : Type*} [Ring R] (P Q : R) :
    (1-P)*(1-Q) - (1-Q) = -P*(1-Q) := by noncomm_ring

theorem residual_cancel {R : Type*} [Ring R] (A U F G a b x : R)
    (h : x = F*a) (k : U*x = G*b) :
    U*A*(F*a) - A*(G*b) = (U*A-A*U)*x := by
  rw [← h, ← k]
  noncomm_ring

theorem window_decomposition {R : Type*} [Ring R] (A B U : R) :
    A*U*B-B*U*A = A*(U*B-B*U)-B*(U*A-A*U)+(A*B-B*A)*U := by
  noncomm_ring

theorem signed_adjoint {R : Type*} [Ring R] [StarRing R] (A B U : R)
    (h : star A=A) (k : star B=B) :
    star (A*U*B-B*U*A) = -(A*star U*B-B*star U*A) := by
  simp only [star_sub, star_mul, h, k]
  noncomm_ring

theorem removal {R : Type*} [Ring R] (W P : R) :
    W-(1-P)*W*(1-P) = W*P + P*W*(1-P) := by noncomm_ring

theorem both_mixed (a b c v : ℝ) (ha : |a| ≤ v) (hb : |b| ≤ v) :
    |(c+a+b)-c| ≤ 2*v := by
  rw [show c+a+b-c=a+b by ring]
  exact (abs_add_le _ _).trans (by linarith)

theorem regularized_minimum (x a f e : ℝ) (he : 0 < e) :
    x^2/(f^2+e^2) ≤ a^2+(x-f*a)^2/e^2 := by
  have hf : 0 < f^2+e^2 := by positivity
  have hx : a^2+(x-f*a)^2/e^2 - x^2/(f^2+e^2) =
      ((f^2+e^2)*a-f*x)^2 / (e^2*(f^2+e^2)) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [hx]
  positivity

theorem parallel_split {R : Type*} [Ring R] (A B K x : R)
    (h : (A+B)*K=1) : A*(K*x)+B*(K*x)=x := by
  rw [← add_mul, ← mul_assoc, h, one_mul]

theorem edge_budget {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (v : ℝ)
    (h : (∑ i ∈ s, a i) ≤ v) (k : (∑ i ∈ s, b i) ≤ v) :
    (∑ i ∈ s, (a i + b i)) ≤ 2*v := by
  rw [Finset.sum_add_distrib]
  linarith

theorem shift_telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f (i+1)-f i)) = f n - f 0 :=
  Finset.sum_range_sub f n

theorem retained_mass {s v e m b : ℝ} (h : v ≤ s + e)
    (he : 2*e ≤ v) (hs : s ≤ b*m) : v ≤ 2*b*m := by linarith

theorem kernel_bound {u v n k : ℝ} (hu : u ≤ k) (hv : v ≤ k)
    (hn : n = u + v) : n ≤ 2*k := by linarith

theorem dual_energy {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (h : ∑ i ∈ s, x i * y i = 0) :
    ∑ i ∈ s, (x i + y i)^2 = ∑ i ∈ s, (x i)^2 + ∑ i ∈ s, (y i)^2 := by
  have he : ∑ i ∈ s, (x i + y i)^2 =
      ∑ i ∈ s, (x i)^2 + ∑ i ∈ s, (y i)^2 + 2 * ∑ i ∈ s, x i * y i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he, h, mul_zero, add_zero]

end Joint46
end

#print axioms Joint46.signed_window
#print axioms Joint46.autocorrelation
#print axioms Joint46.gram_sum
#print axioms Joint46.centered_factor
#print axioms Joint46.second_defect
#print axioms Joint46.gram_defect
#print axioms Joint46.residual_cancel
#print axioms Joint46.window_decomposition
#print axioms Joint46.signed_adjoint
#print axioms Joint46.removal
#print axioms Joint46.both_mixed
#print axioms Joint46.regularized_minimum
#print axioms Joint46.parallel_split
#print axioms Joint46.edge_budget
#print axioms Joint46.shift_telescope
#print axioms Joint46.retained_mass
#print axioms Joint46.kernel_bound
#print axioms Joint46.dual_energy
