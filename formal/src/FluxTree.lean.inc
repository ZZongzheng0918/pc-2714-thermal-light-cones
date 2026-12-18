open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
/-- Only the displayed descendant vectors have to pass the tests.
    Neither orthogonality of distinct strips' projections nor nesting is used. -/
inductive FluxTree (H : SpinMatrix n d) (V : ℕ → Slice n d) :
    Finset ℕ → HS n d → ℝ → Prop where
  | leaf {I z B} (b : ℝ)
      (single : ∀ i ∈ I, flux H V z i ≤ b * ‖z‖^2)
      (cap : (I.card : ℝ) * b ≤ B) : FluxTree H V I z B
  | fork {I z B} (J : Finset ℕ) (many : 1 < J.card)
      (W : ℕ → Slice n d) (S T G : ℕ → Finset ℕ) (err : ℕ → ℕ → ℝ) (b : ℝ)
      (cover : ∀ j ∈ J, I ⊆ (S j ∪ T j) ∪ G j)
      (inside : ∀ j ∈ J, G j ⊆ I)
      (disjoint : (J : Set ℕ).PairwiseDisjoint G)
      (left : ∀ j ∈ J, ∀ i ∈ S j, flux H V z i ≤ flux H V (project (W j) z) i + err j i)
      (right : ∀ j ∈ J, ∀ i ∈ T j, flux H V z i ≤ flux H V ((1-project (W j)) z) i + err j i)
      (cost : (∑ j ∈ J, ((∑ i ∈ S j, err j i) + ∑ i ∈ T j, err j i)) ≤
         (((J.card : ℝ) - 1) * B - (J.card : ℝ) * b) * ‖z‖^2)
      (l : ∀ j ∈ J, FluxTree H V (S j) (project (W j) z) b)
      (r : ∀ j ∈ J, FluxTree H V (T j) ((1-project (W j)) z) b) :
      FluxTree H V I z B

theorem variation_of_tree {V : ℕ → Slice n d} {I : Finset ℕ} {z : HS n d} {B : ℝ}
    (tree : FluxTree H V I z B) : variation H V I z ≤ B * ‖z‖^2 := by
  induction tree with
  | @leaf I z B b single cap =>
    unfold variation
    apply (Finset.sum_le_sum single).trans
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right cap (sq_nonneg _)
  | @fork I z B J many W S T G err b cover inside disjoint left right cost _ _ ihl ihr =>
    have single (j : ℕ) (hj : j ∈ J) :
        variation H V I z ≤ b * ‖z‖^2 +
          ((∑ i ∈ S j, err j i) + ∑ i ∈ T j, err j i) + variation H V (G j) z := by
      have step := split_flux H V z I (S j) (T j) (G j) (W j)
        (cover j hj) (err j) (left j hj) (right j hj)
      have py := congrArg (fun x : ℝ => b*x) (split_energy (W j) z)
      linarith only [step, ihl j hj, ihr j hj, py]
    have ev := Finset.sum_le_sum single
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at ev
    have st := strip_charge H V z I J G inside disjoint
    have pos : 0 < (J.card : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast many)
    apply le_of_mul_le_mul_left _ pos
    linarith only [ev, st, cost]

/-- The width and depth may vary with the orbit. Only the root budget is uniform. -/
def FluxTreeInput (d : ℕ) {α β J : ℝ} (ha : 2 < α) (hb : 0 < β) (hj : 0 ≤ J) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
  ∃ P : Bonds α J H, ∀ x y : Fin n, x ≠ y → ∀ A : SpinMatrix n d, IsUnitObservable x A →
    let V := segments (chartFamily ha hb hj P x y)
    let r := siteDistance x y
    let m := ⌊r/4⌋₊
    ∀ t : ℝ, |t| ≤ r+1 → FluxTree H (fun i => V (m+i)) (Finset.range m)
      (action H t (vec (A*omega β H))) C

theorem current_of_flux_tree {α β J : ℝ} {ha : 2 < α} {hb : 0 < β} {hj : 0 ≤ J}
    (input : FluxTreeInput d ha hb hj) : CurrentInput d ha hb hj := by
  obtain ⟨C,hc,get⟩ := input
  intro δ hd
  obtain ⟨D,hD,bd⟩ := slope_bound δ hd
  refine ⟨max 1 (D*C), le_max_left _ _, ?_⟩
  intro n H hh
  obtain ⟨P,test⟩ := get n H hh
  refine ⟨P,?_⟩
  intro x y hxy A hA V r m t ht
  have init : ‖vec (A*omega β H)‖ ≤ 1 := (hv_left β hh.1 A).trans hA.2.2.le
  let z := action H t (vec (A*omega β H))
  have h : ‖z‖ ≤ 1 :=
    ((action H t).le_of_opNorm_le (action_norm hh.1 t) _).trans (by simpa using init)
  have he : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
  have u := variation_of_tree (test x y hxy A hA t ht)
  exact (current_le_variation bd H V m z).trans ((mul_le_mul_of_nonneg_left
    (u.trans (mul_le_of_le_one_right hc he)) hD).trans (le_max_right _ _))

theorem upper_of_flux_tree (d : ℕ) (α β J ε : ℝ) (ha : 2 < α) (hb : 0 < β)
    (hj : 0 ≤ J) (he : 0 < ε) (input : FluxTreeInput d ha hb hj) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  exact upper_of_current d α β J ε ha hb hj he (current_of_flux_tree input)

end SpinCut
end
