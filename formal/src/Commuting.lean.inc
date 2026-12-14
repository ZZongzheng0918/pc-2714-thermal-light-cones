open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- Commuting on-site and ordered two-site summands. The entry (i,i)
    is the on-site term. Bond signs, fields and degeneracies are free. -/
def CommutingBonds (α J : ℝ) (H : SpinMatrix n d) : Prop :=
  ∃ (T : Finset (Fin n × Fin n)) (D : Fin n × Fin n → SpinMatrix n d),
    H = ∑ p ∈ T, D p ∧
    (∀ i j, i < j → (i,j) ∈ T) ∧
    (∀ p ∈ T, p.1 ≤ p.2 ∧ SupportedOn {p.1,p.2} (D p) ∧ (D p).IsHermitian) ∧
    (∀ p ∈ T, ∀ q ∈ T, Commute (D p) (D q)) ∧
    ∀ i j, i < j → ‖D (i,j)‖ ≤ J * (siteDistance i j)^(-α)

theorem commute_flow {X Y : SpinMatrix n d} (h : Commute X Y)
    (A : SpinMatrix n d) (t : ℝ) :
    heisenberg (X+Y) A t = heisenberg X (heisenberg Y A t) t := by
  unfold heisenberg
  dsimp only
  let c := Complex.I * (t:ℂ)
  have hc : Commute (c • X) (c • Y) := (h.smul_left c).smul_right c
  rw [smul_add, Matrix.exp_add_of_commute _ _ hc,
    neg_add_rev, Matrix.exp_add_of_commute _ _ hc.symm.neg_left.neg_right]
  simp only [c, mul_assoc]

theorem fixed_flow {X : SpinMatrix n d} (h : Commute X A) (t : ℝ) :
    heisenberg X A t = A := by
  let D := (Complex.I * (t:ℂ)) • X
  have hc : Commute D A := h.smul_left _
  change exp D * A * exp (-D) = A
  rw [hc.exp_left.eq,mul_assoc,← Matrix.exp_add_of_commute _ _ (Commute.refl D).neg_right,
      add_neg_cancel, NormedSpace.exp_zero, mul_one]

theorem avoid {ι : Type} (s : Finset ι) (D : ι → SpinMatrix n d)
    (hc : ∀ p ∈ s, ∀ q ∈ s, Commute (D p) (D q))
    (h : ∀ p ∈ s, Commute (D p) A ∨ Commute (D p) B)
    (hab : Commute A B) (t : ℝ) :
    Commute (heisenberg (∑ p ∈ s, D p) A t) B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,fixed_flow (Commute.zero_left A)]
    exact hab
  | @insert p s hp ih =>
    have sub : s ⊆ insert p s := Finset.subset_insert _ _
    have hin : p ∈ insert p s := Finset.mem_insert_self _ _
    have old := ih (fun i hi j hj => hc i (sub hi) j (sub hj)) (fun i hi => h i (sub hi))
    have hs := Commute.sum_left s D (D p) (fun i hi => hc i (sub hi) p hin)
    rw [Finset.sum_insert hp]
    rcases h p hin with ha|hb
    · rw [add_comm,commute_flow hs, fixed_flow ha]
      exact old
    · rw [commute_flow hs.symm]
      let c := Complex.I * (t:ℂ)
      have hcb := hb.smul_left c
      exact (hcb.exp_left.mul_left old).mul_left hcb.neg_left.exp_left

theorem dist_ge_one {x y : Fin n} (h : x ≠ y) : 1 ≤ siteDistance x y := by
  unfold siteDistance
  rw [le_abs]
  rcases lt_or_gt_of_ne h with hx|hx
  · right
    have hy : (x.val:ℝ)+1 ≤ (y.val:ℝ) := by exact_mod_cast (show x.val+1 ≤ y.val by omega)
    linarith
  · left
    have hy : (y.val:ℝ)+1 ≤ (x.val:ℝ) := by exact_mod_cast (show y.val+1 ≤ x.val by omega)
    linarith

theorem commuting_decay {α J β : ℝ}
    (hh : IsPowerLawHamiltonian α J H) (hc : CommutingBonds α J H)
    {x y : Fin n} (hxy : x ≠ y) (ha : IsUnitObservable x A)
    (hb : IsUnitObservable y B) (t : ℝ) :
    thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t)
      ≤ 4 * J * siteDistance x y ^ (-α) * |t| := by
  obtain ⟨T,D,eqh,allpairs,terms,com,bounds⟩ := hc
  let p : Fin n × Fin n := (min x y, max x y)
  let S := T.erase p
  have hp : p ∈ T := by
    apply allpairs
    rcases lt_or_gt_of_ne hxy with h|h
    · simpa only [min_eq_left h.le, max_eq_right h.le] using h
    · simpa only [min_eq_right h.le, max_eq_left h.le] using h
  have dp : ‖D p‖ ≤ J * siteDistance x y ^ (-α) := by
    rcases lt_or_gt_of_ne hxy with h|h
    · simpa [p,min_eq_left h.le,max_eq_right h.le] using bounds x y h
    · rw [dist_symm]
      simpa [p,min_eq_right h.le,max_eq_left h.le] using bounds y x h
  have sub : S ⊆ T := Finset.erase_subset _ _
  have away (q) (hq : q ∈ S) : Commute (D q) A ∨ Commute (D q) B := by
    obtain ⟨hle,supp,_⟩ := terms q (sub hq)
    have hneq : q ≠ p := (Finset.mem_erase.mp hq).1
    by_cases h : x ∈ ({q.1,q.2} : Finset (Fin n))
    · right
      have hn : y ∉ ({q.1,q.2} : Finset (Fin n)) := by
        intro he
        simp only [Finset.mem_insert,Finset.mem_singleton] at h he
        apply hneq
        rcases lt_or_gt_of_ne hxy with hu|hu
        · apply Prod.ext <;> simp only [p,min_eq_left hu.le,max_eq_right hu.le] <;> omega
        · apply Prod.ext <;> simp only [p,min_eq_right hu.le,max_eq_left hu.le] <;> omega
      exact disjoint_comm supp hb.1 (by simpa using hn)
    · left
      exact disjoint_comm supp ha.1 (by simpa using h)
  let Y := ∑ i ∈ S, D i
  have cy : Commute Y (D p) := Commute.sum_left S D (D p) (fun i hi => com i (sub hi) p hp)
  have hd : H = D p + Y := eqh.trans (Finset.add_sum_erase T D hp).symm
  have hy : Y.IsHermitian := by
    have he : Y = H-D p := by rw [hd]; abel
    rw [he]
    exact hh.1.sub (terms p hp).2.2
  let X := heisenberg Y A t
  have hx : ‖X‖ = 1 := (spin_norm hy t A).trans ha.2.2
  have xb : Commute X B := avoid S D (fun i hi j hj => com i (sub hi) j (sub hj))
    away (different_sites hxy ha hb) t
  apply (thermal_le β hh.1 _).trans
  rw [hd,commute_flow cy.symm]
  have endpt := comm_estimate (heisenberg (D p) X t - X) B hb.2.2
  rw [sub_mul, mul_sub, xb.eq, show ∀ u v w : SpinMatrix n d,
      u-w-(v-w)=u-v from fun _ _ _ => by abel] at endpt
  apply endpt.trans
  have dif := (norm_evolve_sub (terms p hp).2.2 X t).trans
    (mul_le_mul_of_nonneg_right ((comm_estimate _ X hx).trans
      (mul_le_mul_of_nonneg_left dp (by norm_num : (0:ℝ) ≤ 2))) (abs_nonneg t))
  linarith

/-- An unconditional linear window for a nontrivial interacting subclass.
    The light-cone constant is independent of d, β and the chain. -/
theorem commuting_window (d : ℕ) (α β J ε : ℝ)
    (ha : 1 ≤ α) (hj : 0 ≤ J) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        CommutingBonds α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  let c := ε / (4*(J+1))
  have c0 : 0 < c := by unfold c; positivity
  refine ⟨c,c0,?_⟩
  intro n H hh hc x y hxy A B ho hp t ht
  have h := dist_ge_one hxy
  have r0 : 0 < siteDistance x y := by linarith
  have hr := Real.rpow_le_rpow_of_exponent_le h (show -α ≤ -1 by linarith)
  rw [Real.rpow_neg_one] at hr
  apply (commuting_decay hh hc hxy ho hp t).trans
  calc
    _ ≤ 4*J*(siteDistance x y)⁻¹ * (c*siteDistance x y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity)) ht (abs_nonneg _) (by positivity)
    _ = 4*J*c := by field_simp
    _ ≤ ε := by
      have ht' : c * (4*(J+1)) = ε := div_mul_cancel₀ _ (by positivity)
      linarith

end SpinCut
end
