open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
/-- An upper certificate can use dyadic frequencies unrelated to the spectrum. -/
def capSignal (b u : ℕ → ℝ) (N : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range N, b i * (1 - Real.cos (u i*t))

def capCost (b u : ℕ → ℝ) (N : ℕ) :=
  ∑ i ∈ Finset.range N, b i * |u i|

theorem cap_nonneg (b u : ℕ → ℝ) (N : ℕ) (hb : ∀ i < N, 0 ≤ b i) (t : ℝ) :
    0 ≤ capSignal b u N t := by
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hb i (Finset.mem_range.mp hi))
    (sub_nonneg.mpr (Real.cos_le_one _))

theorem cap_band (x : ℝ) (lo : 1/2 ≤ |x|) (hi : |x| ≤ 1) :
    1 - Real.cos (1/2) ≤ 1 - Real.cos x := by
  have z := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 1/2)
    (show |x| ≤ Real.pi by linarith [Real.pi_gt_three]) lo
  rw [Real.cos_abs] at z
  linarith

theorem cap_cover (b u : ℕ → ℝ) (N : ℕ) (hb : ∀ i < N, 0 ≤ b i)
    (t z : ℝ) (h : z ≤ 0 ∨ ∃ i < N,
        1/2 ≤ |u i*t| ∧ |u i*t| ≤ 1 ∧ z ≤ b i * (1 - Real.cos (1/2))) :
    z ≤ capSignal b u N t := by
  rcases h with h | ⟨i,hi,lo,up,hz⟩
  · exact h.trans (cap_nonneg b u N hb t)
  · have w := mul_le_mul_of_nonneg_left (cap_band _ lo up) (hb i hi)
    apply (hz.trans w).trans
    unfold capSignal
    exact Finset.single_le_sum (f := fun j => b j * (1-Real.cos (u j*t)))
      (fun j hj => mul_nonneg (hb j (Finset.mem_range.mp hj))
        (sub_nonneg.mpr (Real.cos_le_one _))) (Finset.mem_range.mpr hi)

theorem cap_pairs (b u : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    capSignal b u N t = pairedSignal b 0 0 u 0 N t := by
  simp [capSignal,pairedSignal]

theorem cap_cost_pairs (b u : ℕ → ℝ) (N : ℕ) (hb : ∀ i < N, 0 ≤ b i) :
    capCost b u N = pairCost b 0 u N := by
  unfold capCost pairCost
  apply Finset.sum_congr rfl
  intro i hi
  simp [abs_of_nonneg (hb i (Finset.mem_range.mp hi))]

def CoverInput (d : ℕ) {α β J : ℝ} (ha : 2 < α) (hb : 0 < β) (hj : 0 ≤ J) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
  ∃ P : Bonds α J H, ∀ x y : Fin n, x ≠ y → ∀ A : SpinMatrix n d, IsUnitObservable x A →
    let V := segments (chartFamily ha hb hj P x y)
    let r := siteDistance x y
    let m := ⌊r/4⌋₊
    let z := vec (A*omega β H)
    ∃ (b u : ℕ → ℝ) (N : ℕ), (∀ i < N, 0 ≤ b i) ∧ capCost b u N ≤ C ∧
      ∀ t : ℝ, |t| ≤ r →
        let w := evenMass H V m z t - (m * η + C)
        w ≤ 0 ∨ ∃ i < N, 1/2 ≤ |u i*t| ∧ |u i*t| ≤ 1 ∧
          w ≤ b i * (1 - Real.cos (1/2))

theorem balance_of_cover {α β J : ℝ} {ha : 2 < α} {hb : 0 < β} {hj : 0 ≤ J}
    (input : CoverInput d ha hb hj) : BalanceInput d ha hb hj := by
  intro η he
  obtain ⟨C,hC,get⟩ := input η he
  refine ⟨C,hC,?_⟩
  intro n H hh
  obtain ⟨P,test⟩ := get n H hh
  refine ⟨P,?_⟩
  intro x y hxy A hA V r m z
  obtain ⟨b,u,N,hb',cost,near⟩ := test x y hxy A hA
  refine ⟨b,0,0,u,0,N,fun _ _ => le_rfl,(cap_cost_pairs b u N hb').symm.le.trans cost,?_⟩
  intro t ht
  rw [← cap_pairs,add_comm (↑m*η+C)]
  exact sub_le_iff_le_add.mp (cap_cover b u N hb' t _ (near t ht))

theorem upper_of_cover (d : ℕ) (α β J ε : ℝ) (ha : 2 < α) (hb : 0 < β)
    (hj : 0 ≤ J) (he : 0 < ε) (input : CoverInput d ha hb hj) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  exact upper_of_balance d α β J ε ha hb hj he (balance_of_cover input)

end SpinCut
end
