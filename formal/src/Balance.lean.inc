open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
/-- A finite representation of a low-frequency trace. Each paid term pairs
    two frequencies. The last sum is one-sided and costs nothing. -/
def pairedSignal (a p u v w : ℕ → ℝ) (N : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range N, (a i * (Real.cos (u i*t) - Real.cos (v i*t)) +
    p i * (Real.cos (w i*t) - 1))

def pairCost (a u v : ℕ → ℝ) (N : ℕ) :=
  ∑ i ∈ Finset.range N, |a i| * |u i-v i|

theorem beat_cos_bound (u v t : ℝ) :
    |Real.cos (u*t) - Real.cos (v*t)| ≤ |u-v| * |t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s:=Set.univ) (f:=Real.cos) (f':=fun x => -Real.sin x)
    (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt)
    (C:=1) (fun x _ => by rw [Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one _)
    convex_univ (Set.mem_univ (v*t)) (Set.mem_univ (u*t))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,← sub_mul,abs_mul] at h
  exact h

theorem paired_bound (a p u v w : ℕ → ℝ) (N : ℕ) (t : ℝ)
    (hp : ∀ i < N, 0 ≤ p i) :
    pairedSignal a p u v w N t ≤ pairCost a u v N * |t| := by
  unfold pairedSignal pairCost
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have z := mul_nonpos_of_nonneg_of_nonpos (hp i (Finset.mem_range.mp hi))
    (sub_nonpos.mpr (Real.cos_le_one (w i*t)))
  apply (add_le_of_nonpos_right z).trans
  apply (le_abs_self _).trans
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (beat_cos_bound _ _ _) (abs_nonneg _)

def evenMass (H : SpinMatrix n d) (V : ℕ → Slice n d) (m : ℕ) (z : HS n d) (t : ℝ) :=
  (frontMass V m (action H t z) + frontMass V m (action H (-t) z)) / 2

theorem mass_nonneg (V : ℕ → Slice n d) (m : ℕ) (z : HS n d) :
    0 ≤ frontMass V m z := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem mass_even_le (H : SpinMatrix n d) (V : ℕ → Slice n d) (m : ℕ) (z : HS n d) (t : ℝ) :
    frontMass V m (action H t z) ≤ 2 * evenMass H V m z t := by
  unfold evenMass
  linarith only [mass_nonneg V m (action H (-t) z)]

/-- The free constant is bounded by the filtered mass at zero.
    The uniform approximation is required only in the upper direction. -/
def BalanceInput (d : ℕ) {α β J : ℝ} (ha : 2 < α) (hb : 0 < β) (hj : 0 ≤ J) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
  ∃ P : Bonds α J H, ∀ x y : Fin n, x ≠ y → ∀ A : SpinMatrix n d, IsUnitObservable x A →
    let V := segments (chartFamily ha hb hj P x y)
    let r := siteDistance x y
    let m := ⌊r/4⌋₊
    let z := vec (A*omega β H)
    ∃ (a p u v w : ℕ → ℝ) (N : ℕ), (∀ i < N, 0 ≤ p i) ∧ pairCost a u v N ≤ C ∧
      ∀ t : ℝ, |t| ≤ r →
        evenMass H V m z t ≤ m * η + C + pairedSignal a p u v w N t

theorem net_of_balance {α β J : ℝ} {ha : 2 < α} {hb : 0 < β} {hj : 0 ≤ J}
    (input : BalanceInput d ha hb hj) : NetInput d ha hb hj := by
  intro η he
  obtain ⟨C,hC,get⟩ := input (η/2) (by positivity)
  refine ⟨2*C,by linarith,?_⟩
  intro n H hh
  obtain ⟨P,test⟩ := get n H hh
  refine ⟨P,?_⟩
  intro x y hxy A hA V r m z t ht
  obtain ⟨a,p,u,v,w,N,hp,cost,near⟩ := test x y hxy A hA
  have e : evenMass H V m z t ≤ m * (η/2) + C + pairedSignal a p u v w N t := near t ht
  have b := (paired_bound a p u v w N t hp).trans
    (mul_le_mul_of_nonneg_right cost (abs_nonneg t))
  rw [net_integral hh.1]
  linarith only [e,b,mass_even_le H V m z t,mass_nonneg V m (action H 0 z)]

theorem upper_of_balance (d : ℕ) (α β J ε : ℝ) (ha : 2 < α) (hb : 0 < β)
    (hj : 0 ≤ J) (he : 0 < ε) (input : BalanceInput d ha hb hj) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  exact upper_of_net d α β J ε ha hb hj he (net_of_balance input)

end SpinCut
end
