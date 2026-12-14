open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- A discrete one-step statement in terms of the unnormalized ODE
    solutions. In particular no thermally filtered probe is an input. -/
def AffineInput (d : ℕ) (α β J : ℝ) (hj : 0 ≤ J) : Prop :=
  ∃ (f : ℝ → ℂ) (C : ℝ), Integrable f ∧ 0 ≤ C ∧
  ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
  ∃ P : Bonds α J H, ∀ x y : Fin n, x ≠ y →
    ∃ (U : ∀ k, AffineFlow hj f β P (rightOf x y k)) (V : ℕ → Slice n d),
      (∀ k z, z ∈ V k ↔ ∃ Y : SpinMatrix n d, Away (rightOf x y k) Y ∧
        z = vec ((U k).S 1 * Y * (U k).T 1 * omega β H)) ∧
      UnitStep H V (α-3/2) C

theorem bulk_of_affine {α β J : ℝ} (ha : 2 < α) (hj : 0 ≤ J)
    (raw : AffineInput d α β J hj) : BulkInput d α β J hj := by
  obtain ⟨f,C,hf,hc,get⟩ := raw
  obtain ⟨h₁,h₂⟩ := growth_bounds α hj f
  refine ⟨f,allowance α J f,C,hf,h₁.trans h₂,hc,?_⟩
  intro n H hh
  obtain ⟨P,choices⟩ := get n H hh
  refine ⟨P,?_⟩
  intro x y hxy
  obtain ⟨U,V,mem,step⟩ := choices x y hxy
  choose G gs gt paths using (fun k => bounded_chart ha hf (right_straight x y k) (U k))
  let W : TransportFamily hj f β (allowance α J f) P x y := ⟨G,paths⟩
  refine ⟨W,?_⟩
  have eq : segments W = V := by
    funext k
    apply Submodule.ext
    intro z
    rw [mem]
    change (∃ Y : SpinMatrix n d, Away (rightOf x y k) Y ∧
      z = vec ((G k).S * Y * (G k).T * omega β H)) ↔ _
    rw [gs,gt]
  rw [eq]
  exact step

theorem upper_of_affine (d : ℕ) (α β J ε : ℝ) (hα : 5/2 < α)
    (hj : 0 ≤ J) (he : 0 < ε) (raw : AffineInput d α β J hj) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  exact upper_of_bulk d α β J ε hα hj he (bulk_of_affine (by linarith) hj raw)

end SpinCut
end
