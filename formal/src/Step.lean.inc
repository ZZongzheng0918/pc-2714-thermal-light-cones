open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- A single volume-uniform short-time estimate on specified subspaces.
    No transport or end-point localization hypothesis is included. -/
def StepInput (d : ℕ) {α β J : ℝ} (ha : 2 < α) (hb : 0 < β) (hj : 0 ≤ J) : Prop :=
  ∃ s C : ℝ, 1 < s ∧ 0 ≤ C ∧
  ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
  ∃ P : Bonds α J H, ∀ x y : Fin n, x ≠ y →
    UnitStep H (segments (chartFamily ha hb hj P x y)) s C

theorem upper_of_step (d : ℕ) (α β J ε : ℝ) (ha : 2 < α) (hb : 0 < β)
    (hj : 0 ≤ J) (he : 0 < ε) (step : StepInput d ha hb hj) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  obtain ⟨s,C,hs,hc,get⟩ := step
  apply upper_of_bare_at d α β J ε s ha hs hj he
  apply bare_of_bulk_at ha (by linarith : 0 ≤ s) hj
  have g := growth_bounds α hj (bath (pitch β))
  refine ⟨bath (pitch β),allowance α J (bath (pitch β)),C,(bath_filter hb).int,
    g.1.trans g.2,hc,?_⟩
  intro n H hh
  obtain ⟨P,test⟩ := get n H hh
  exact ⟨P,fun x y hxy => ⟨chartFamily ha hb hj P x y,test x y hxy⟩⟩

end SpinCut
end
