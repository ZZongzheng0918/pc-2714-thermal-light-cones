import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Supplement to the high-temperature front estimate, PC-2714.
   The trace is abstract. Only the displayed hypotheses are used. -/
noncomputable section
namespace ThermalFront

section
variable {R : Type*} [Ring R]

/-- The trace-class factor enters on the right of the observable.
This identity keeps the order of every factor. -/
theorem conditional (E : R →+ R) (A B V D M : R)
    (move : ∀ W, E (A * W) = E (W * A))
    (swap : V * A = A * V) (modular : M * D = D * A) :
    E (V * (A*B-B*A) * D) = E (V*B*(M-A)*D) := by
  have turn : E (V*A*B*D) = E (V*B*M*D) := by
    calc
      _ = E (A*(V*B*D)) := by rw [swap]; congr 1; noncomm_ring
      _ = E ((V*B*D)*A) := move _
      _ = E (V*B*M*D) := by rw [mul_assoc (V*B) M D, modular]; congr 1; noncomm_ring
  rw [mul_sub, sub_mul, map_sub, mul_sub, sub_mul, map_sub]
  rw [← mul_assoc V A B, turn, ← mul_assoc V B A]

/-- With a tilted test O, cycling A leaves a second commutator. -/
theorem tilted (E : R →+ R) (A B V D M O : R)
    (move : ∀ W, E (A * W) = E (W * A))
    (swap : V * A = A * V) (modular : M * D = D * A) :
    E (V * (A*B-B*A) * O * D) =
      E (V*B*(M-A)*O*D) + E (V*B*(O*M-M*O)*D) := by
  have turn : E (V*A*B*O*D) = E (V*B*O*M*D) := by
    calc
      _ = E (A*(V*B*O*D)) := by rw [swap]; congr 1; noncomm_ring
      _ = E ((V*B*O*D)*A) := move _
      _ = E (V*B*O*M*D) := by rw [mul_assoc (V*B*O) M D, modular]; congr 1; noncomm_ring
  rw [mul_sub, sub_mul, sub_mul, map_sub, ← mul_assoc V A B, turn, ← map_sub, ← map_add]
  congr 1
  noncomm_ring

/-- Pull a left coefficient through the difference of two prefix projections. -/
theorem factor (E F : R →+ R) (X U B : R)
    (hB : B*X=X*B)
    (hE : E ((U*X-X*U)*B)=(U*X-X*U)*E B)
    (hF : F ((U*X-X*U)*B)=(U*X-X*U)*F B) :
    (E-F) (U*B*X-X*(U*B)) = (U*X-X*U)*(E-F) B := by
  rw [show U*B*X-X*(U*B)=(U*X-X*U)*B by rw [mul_assoc U B X,hB]; noncomm_ring]
  simp only [AddMonoidHom.sub_apply,hE,hF,mul_sub]

end

/-- A bound on the sum over old and new endpoints with the old endpoint
orthogonal. H is a bound on the moment in each column. -/
theorem squareBudget {I K : Type*} (s : Finset I) (t : Finset K)
    (p H : I → ℝ) (u : K → I → ℝ) (Y : K → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (orth : ∀ k ∈ t, Y k ^ 2 ≤ ∑ i ∈ s, p i * (u k i)^2)
    (column : ∀ i ∈ s, ∑ k ∈ t, (u k i)^2 ≤ H i) :
    ∑ k ∈ t, Y k ^ 2 ≤ ∑ i ∈ s, p i * H i := by
  apply (Finset.sum_le_sum orth).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (column i hi) (hp i hi)

#print axioms conditional
#print axioms tilted
#print axioms factor
#print axioms squareBudget
end ThermalFront
