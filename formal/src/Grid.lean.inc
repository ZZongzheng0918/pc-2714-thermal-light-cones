open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
/-- Physical frequencies are used here. m multiplies the per-cut cost. -/
def GridInput (d : ℕ) {α β J : ℝ} (ha : 2 < α) (hb : 0 < β) (hj : 0 ≤ J) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
  ∃ P : Bonds α J H, ∀ x y : Fin n, x ≠ y → ∀ A : SpinMatrix n d, IsUnitObservable x A →
    let V := segments (chartFamily ha hb hj P x y)
    let r := siteDistance x y
    let m := ⌊r/4⌋₊
    let z := vec (A*omega β H)
    ∃ (a u : ℕ → ℝ) (N : ℕ), gridOrdered u N ∧ m * freqCost a u N ≤ C ∧
      ∀ t : ℝ, |t| ≤ r →
        evenMass H V m z t ≤ m * η + C + m * freqSignal a u N t

theorem net_of_grid {α β J : ℝ} {ha : 2 < α} {hb : 0 < β} {hj : 0 ≤ J}
    (input : GridInput d ha hb hj) : NetInput d ha hb hj := by
  intro η he
  obtain ⟨C,hC,get⟩ := input (η/2) (by positivity)
  refine ⟨2*C,by linarith,?_⟩
  intro n H hh
  obtain ⟨P,test⟩ := get n H hh
  refine ⟨P,?_⟩
  intro x y hxy A hA V r m z t ht
  obtain ⟨a,u,N,hx,cost,near⟩ := test x y hxy A hA
  have e : evenMass H V m z t ≤ m * (η/2) + C + m * freqSignal a u N t := near t ht
  have b := mul_le_mul_of_nonneg_left (freq_bound a u hx t) (Nat.cast_nonneg (α:=ℝ) m)
  rw [← mul_assoc] at b
  have w : (m:ℝ) * freqCost a u N ≤ C := cost
  have zt := b.trans (mul_le_mul_of_nonneg_right w (abs_nonneg t))
  rw [net_integral hh.1]
  linarith only [e,zt,mass_even_le H V m z t,mass_nonneg V m (action H 0 z)]

/-- Sufficient two-energy certificate. The splitting scale can depend on the instance. -/
def GridSquareInput (d : ℕ) {α β J : ℝ} (ha : 2 < α) (hb : 0 < β) (hj : 0 ≤ J) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
  ∃ P : Bonds α J H, ∀ x y : Fin n, x ≠ y → ∀ A : SpinMatrix n d, IsUnitObservable x A →
    let V := segments (chartFamily ha hb hj P x y)
    let r := siteDistance x y
    let m := ⌊r/4⌋₊
    let z := vec (A*omega β H)
    ∃ (a u : ℕ → ℝ) (N : ℕ) (R : ℝ), gridOrdered u N ∧ 0 < R ∧
      m * (R + tailSquare u (freqTail a N) N + tailSquare u (torqueTail a u N) N / R^2) ≤ C ∧
      ∀ t : ℝ, |t| ≤ r →
        evenMass H V m z t ≤ m * η + C + m * freqSignal a u N t

theorem grid_of_square {α β J : ℝ} {ha : 2 < α} {hb : 0 < β} {hj : 0 ≤ J}
    (input : GridSquareInput d ha hb hj) : GridInput d ha hb hj := by
  intro η he
  obtain ⟨C,hC,get⟩ := input η he
  refine ⟨C,hC,?_⟩
  intro n H hh
  obtain ⟨P,test⟩ := get n H hh
  refine ⟨P,?_⟩
  intro x y hxy A hA V r m z
  obtain ⟨a,u,N,R,hx,hr,cost,near⟩ := test x y hxy A hA
  exact ⟨a,u,N,hx,(mul_le_mul_of_nonneg_left (freq_square_bound a u hx hr)
    (Nat.cast_nonneg (α:=ℝ) m)).trans cost,near⟩

theorem upper_of_grid_square (d : ℕ) (α β J ε : ℝ) (ha : 2 < α) (hb : 0 < β)
    (hj : 0 ≤ J) (he : 0 < ε) (input : GridSquareInput d ha hb hj) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  exact upper_of_net d α β J ε ha hb hj he (net_of_grid (grid_of_square input))

end SpinCut
end
