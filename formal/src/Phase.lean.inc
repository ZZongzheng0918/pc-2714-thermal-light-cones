open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
theorem phase_scalar {Y m Z C η T G j : ℝ}
    (hη : 0 < η) (hm : 0 ≤ m) (hc : 0 ≤ C) (ht : 0 ≤ T) (hG : 0 < G)
    (hj : m*j ≤ G*T) (hz : m*Z ≤ m*η^2+C*(1+m*j/G))
    (hy : Y^2 ≤ m^2*Z) :
    Y ≤ m*η+C/(2*η)*(1+T) := by
  have hd : m*j/G ≤ T := (div_le_iff₀ hG).mpr (by linarith)
  have h1 : m*Z ≤ m*η^2+C*(1+T) :=
    hz.trans (by gcongr)
  have h2 : Y^2 ≤ (m*η)^2 + m*C*(1+T) := by
    linarith only [hy,mul_le_mul_of_nonneg_left h1 hm]
  have heq : 2*(m*η)*(C/(2*η)*(1+T)) = m*C*(1+T) := by
    field_simp
  have h3 : Y^2 ≤ (m*η+C/(2*η)*(1+T))^2 := by
    nlinarith only [heq,h2,sq_nonneg (C/(2*η)*(1+T))]
  exact le_of_sq_le_sq h3 (by positivity)

/-- Nonnegative samples, with the factor from the local averaging bound absorbed
    into Z. A cover of the relevant times by sample indices is part of the input. -/
def PhaseInput (d : ℕ) {α β J : ℝ} (ha : 2 < α) (hb : 0 < β) (hj : 0 ≤ J) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
  ∃ P : Bonds α J H, ∀ x y : Fin n, x ≠ y → ∀ A : SpinMatrix n d, IsUnitObservable x A →
    let V := segments (chartFamily ha hb hj P x y)
    let r := siteDistance x y
    let m := ⌊r/4⌋₊
    let z := vec (A*omega β H)
    ∃ (G : ℝ) (Z : ℕ → ℝ), 0 < G ∧
      (∀ j : ℕ, (j:ℝ) ≤ G → 0 ≤ Z j ∧ m*Z j ≤ m*η^2+C*(1+(m:ℝ)*j/G)) ∧
      ∀ t : ℝ, |t| ≤ r → ∃ j : ℕ, (j:ℝ) ≤ G ∧ (m:ℝ)*j ≤ G*|t| ∧
        (evenMass H V m z t)^2 ≤ (m:ℝ)^2 * Z j

theorem net_of_phase {α β J : ℝ} {ha : 2 < α} {hb : 0 < β} {hj : 0 ≤ J}
    (input : PhaseInput d ha hb hj) : NetInput d ha hb hj := by
  intro η he
  obtain ⟨C,hC,get⟩ := input (η/2) (by positivity)
  have hn : 0 ≤ C := by linarith
  refine ⟨1 + 2 * (C/(2*(η/2))),le_add_of_nonneg_right (by positivity),?_⟩
  intro n H hh
  obtain ⟨P,test⟩ := get n H hh
  refine ⟨P,?_⟩
  intro x y hxy A hA V r m z t ht
  obtain ⟨G,Z,hG,control,matchZ⟩ := test x y hxy A hA
  obtain ⟨j,hjG,hjt,hy⟩ := matchZ t ht
  have zt : evenMass H V m z t ≤ m * (η/2) + C/(2*(η/2))*(1+|t|) :=
    phase_scalar (by positivity) (Nat.cast_nonneg m) (by linarith) (abs_nonneg t) hG
      hjt (control j hjG).2 hy
  rw [net_integral hh.1]
  linarith only [zt,mass_even_le H V m z t,mass_nonneg V m (action H 0 z),abs_nonneg t]

theorem upper_of_phase (d : ℕ) (α β J ε : ℝ) (ha : 2 < α) (hb : 0 < β)
    (hj : 0 ≤ J) (he : 0 < ε) (input : PhaseInput d ha hb hj) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  exact upper_of_net d α β J ε ha hb hj he (net_of_phase input)

end SpinCut
end
