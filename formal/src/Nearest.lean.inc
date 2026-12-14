open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d} {K : ℝ}

/- Label the bonds relative to the first probe. Only the bonds
    between the probes are required to have individual bounds. -/
set_option maxHeartbeats 550000 in
theorem ordered_layers (T : Finset ℕ) (D : ℕ → SpinMatrix n d) (s : ℕ → ℤ)
    (m : ℕ) (hk : 0 ≤ K) (he : H = ∑ i ∈ T, D i)
    (hi : Function.Injective s) (hd : ∀ i ∈ T, (D i).IsHermitian)
    (hn : ∀ i ∈ T, 0 ≤ s i → s i ≤ m → ‖D i‖ ≤ K)
    (hc : ∀ i ∈ T, ∀ k ∈ T, s k+1 < s i → Commute (D i) (D k))
    (ha : ∀ i ∈ T, 0 < s i → Commute (D i) A)
    (hb : ∀ i ∈ T, s i < m → Commute (D i) B) :
    Nonempty (Layers H A B K m) := by
  let X : ℕ → SpinMatrix n d := fun j =>
    ∑ i ∈ T, if s i < (j:ℤ) ∨ m < j then D i else 0
  let C : ℕ → SpinMatrix n d := fun j =>
    ∑ i ∈ T, if s i = (j:ℤ) ∧ j ≤ m then D i else 0
  let Y : ℕ → SpinMatrix n d := fun j =>
    ∑ i ∈ T, if (m:ℤ) < s i ∧ j = m then D i else 0
  refine ⟨⟨X,C,Y,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j
    unfold X
    change (∑ i ∈ T, if s i < (j:ℤ) ∨ m < j then D i else 0)ᴴ = _
    rw [conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro i h
    split_ifs
    · exact (hd i h).eq
    · exact conjTranspose_zero
  · simp [X,he]
  · intro j
    unfold X C Y
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> first | omega | simp
  · intro j
    unfold C
    by_cases has : ∃ i ∈ T, s i = (j:ℤ) ∧ j ≤ m
    · obtain ⟨i,it,si,jm⟩ := has
      rw [Finset.sum_eq_single_of_mem i it,ite_eq_left ⟨si,jm⟩]
      · exact hn i it (by omega) (by omega)
      · intro k _ ki
        exact ite_eq_right (fun h => ki (hi (h.1.trans si.symm)))
    · rw [Finset.sum_eq_zero (fun i it => ite_eq_right (fun h => has ⟨i,it,h⟩)),norm_zero]
      exact hk
  · intro j
    unfold X Y
    constructor
    · apply Commute.sum_left
      intro i it
      split_ifs with h
      · apply Commute.sum_right
        intro k kt
        split_ifs with w
        · exact hc i it k kt (by omega)
        · exact Commute.zero_right _
      · exact Commute.zero_left _
    · apply Commute.sum_left
      intro i it
      split_ifs with h
      · exact ha i it (by omega)
      · exact Commute.zero_left _
  · intro j
    unfold X C
    constructor
    · apply Commute.sum_left
      intro i it
      split_ifs with h
      · apply Commute.sum_right
        intro k kt
        split_ifs with w
        · exact hc i it k kt (by omega)
        · exact Commute.zero_right _
      · exact Commute.zero_left _
    · apply Commute.sum_left
      intro i it
      split_ifs with h
      · exact ha i it (by omega)
      · exact Commute.zero_left _
  · unfold X
    apply Commute.sum_left
    intro i it
    split_ifs with h
    · exact hb i it (by omega)
    · exact Commute.zero_left _

/-- A nearest-neighbour chain. Each edge can contain local fields on
    its endpoints. No commutativity is imposed on overlapping edges. -/
def NearChain (K : ℝ) (H : SpinMatrix n d) : Prop :=
  ∃ D : ℕ → SpinMatrix n d, H = ∑ i ∈ Finset.range (n-1), D i ∧
    ∀ i ∈ Finset.range (n-1), (D i).IsHermitian ∧ ‖D i‖ ≤ K ∧
      SupportedOn (Finset.univ.filter (fun z : Fin n => z.val = i ∨ z.val = i+1)) (D i)

theorem nearest_layers (hk : 0 ≤ K) (hc : NearChain K H)
    {x y : Fin n} (hxy : x ≠ y) (ha : IsUnitObservable x A) (hb : IsUnitObservable y B) :
    HasLayers H K x y A B := by
  obtain ⟨D,eh,e⟩ := hc
  let s := fun i : ℕ => if x < y then (i:ℤ) - (x.val:ℤ) else (x.val:ℤ) - (i:ℤ) - 1
  obtain ⟨m,hdis,hm⟩ : ∃ m : ℕ, siteDistance x y = (m:ℝ)+1 ∧
      (if x < y then (y.val:ℤ)-x.val else (x.val:ℤ)-y.val) = (m:ℤ)+1 := by
    unfold siteDistance
    rcases lt_or_gt_of_ne hxy with h|h
    · refine ⟨y.val-x.val-1,?_,by rw [ite_eq_left h]; omega⟩
      have hz : (x.val:ℝ) ≤ y.val := by exact_mod_cast (show x.val ≤ y.val from h.le)
      rw [abs_of_nonpos (sub_nonpos.mpr hz),neg_sub]
      have he : (y.val:ℝ) = x.val + (((y.val-x.val-1:ℕ):ℝ)+1) := by
        exact_mod_cast (show y.val = x.val + ((y.val-x.val-1)+1) by omega)
      linarith
    · refine ⟨x.val-y.val-1,?_,by rw [ite_eq_right h.not_gt]; omega⟩
      have hz : (y.val:ℝ) ≤ x.val := by exact_mod_cast (show y.val ≤ x.val from h.le)
      rw [abs_of_nonneg (sub_nonneg.mpr hz)]
      have he : (x.val:ℝ) = y.val + (((x.val-y.val-1:ℕ):ℝ)+1) := by
        exact_mod_cast (show x.val = y.val + ((x.val-y.val-1)+1) by omega)
      linarith
  refine ⟨m,hdis.le,ordered_layers _ D s m hk eh ?_ (fun i it => (e i it).1)
    (fun i it _ _ => (e i it).2.1) ?_ ?_ ?_⟩
  · intro i j hs
    unfold s at hs
    split_ifs at hs <;> omega
  · intro i it k kt gap
    apply disjoint_comm (e i it).2.2 (e k kt).2.2
    apply Finset.disjoint_left.mpr
    intro z zi zk
    simp only [Finset.mem_filter] at zi zk
    unfold s at gap
    split_ifs at gap <;> omega
  · intro i it h
    apply disjoint_comm (e i it).2.2 ha.1
    apply Finset.disjoint_left.mpr
    intro z zi zx
    rw [Finset.mem_singleton] at zx
    subst z
    simp only [Finset.mem_filter] at zi
    unfold s at h
    split_ifs at h <;> omega
  · intro i it h
    apply disjoint_comm (e i it).2.2 hb.1
    apply Finset.disjoint_left.mpr
    intro z zi zy
    rw [Finset.mem_singleton] at zy
    subst z
    simp only [Finset.mem_filter] at zi
    unfold s at h
    split_ifs at h hm <;> omega

theorem nearest_window (d : ℕ) (α β J K ε : ℝ) (hk : 0 ≤ K) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H → NearChain K H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  obtain ⟨c,hc,bound⟩ := layered_window d α β J K ε hk he
  refine ⟨c,hc,?_⟩
  intro n H hh chain x y hxy A B ha hb
  exact bound n H hh x y hxy A B ha hb (nearest_layers hk chain hxy ha hb)

end SpinCut
end
