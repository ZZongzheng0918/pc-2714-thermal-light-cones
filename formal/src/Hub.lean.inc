open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H Q A B : SpinMatrix n d}

/-- Duhamel comparison for arbitrary Hermitian generators, in operator norm. -/
theorem generator_stability (hh : H.IsHermitian) (hq : Q.IsHermitian)
    (ha : ‖A‖ = 1) (t : ℝ) :
    ‖heisenberg H A t - heisenberg Q A t‖ ≤ 2*‖H-Q‖*|t| := by
  have hd (s : ℝ) : ‖deriv (relative H Q A) s‖ ≤ 2*‖H-Q‖ := by
    rw [(relative_deriv H Q A s).deriv,relative_rate_norm hh]
    apply (layer_comm _ _).trans
    rw [spin_norm hq,ha,mul_one]
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le (f:=relative H Q A) (C:=2*‖H-Q‖)
    (fun s _ => (relative_deriv H Q A s).differentiableAt) (fun s _ => hd s)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
  have h0 : relative H Q A 0 = 0 := by simp [relative,heisenberg]
  rwa [h0,sub_zero,relative_norm hh,sub_zero,Real.norm_eq_abs] at hb

theorem cut_bound (hh : H.IsHermitian) (hq : Q.IsHermitian)
    (ha : ‖A‖ = 1) (hb : ‖B‖ = 1) (hab : Commute A B)
    (separate : ∃ X Y : SpinMatrix n d, Q = X+Y ∧ Commute X Y ∧ Commute X B ∧ Commute Y A)
    (β t : ℝ) :
    thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t)
      ≤ 4*‖H-Q‖*|t| := by
  have hc : Commute (heisenberg Q A t) B := by
    obtain ⟨X,Y,rfl,hxy,hxb,hya⟩ := separate
    rw [commute_flow hxy, fixed_flow hya]
    exact (stays hxb.symm hab.symm t).symm
  apply (thermal_le β hh _).trans
  have hend := comm_estimate (heisenberg H A t - heisenberg Q A t) B hb
  rw [sub_mul,mul_sub,hc.eq,show ∀ X Y Z : SpinMatrix n d, X-Z-(Y-Z)=X-Y
      from fun _ _ _ => by abel] at hend
  exact hend.trans (by linarith [generator_stability hh hq ha t])

/-- Long bonds share one hub. Fields on the leaves, at the hub, and
    interactions on different arms need not commute. -/
def HubChain (α J : ℝ) (H : SpinMatrix n d) : Prop :=
  ∃ (o : Fin n) (S D : Fin n → SpinMatrix n d),
    H = ∑ i, (S i + D i) ∧
    (∀ i, SupportedOn {i} (S i) ∧ SupportedOn {i,o} (D i)) ∧
    ∀ i, i ≠ o → (D i).IsHermitian ∧ ‖D i‖ ≤ J * (siteDistance i o)^(-α)

theorem isolate_leaf {o z : Fin n} (hz : z ≠ o) (S D : Fin n → SpinMatrix n d)
    (he : H = ∑ i, (S i + D i))
    (hs : ∀ i, SupportedOn {i} (S i) ∧ SupportedOn {i,o} (D i))
    (ha : SupportedOn {z} A) (hb : Commute (S z) B) :
    ∃ X Y : SpinMatrix n d, H-D z = X+Y ∧ Commute X Y ∧ Commute X B ∧ Commute Y A := by
  let R := ∑ i ∈ Finset.univ.erase z, (S i + D i)
  have sep (M : SpinMatrix n d) (hm : SupportedOn {z} M) : Commute R M := by
    apply Commute.sum_left
    intro i hi
    have h : i ≠ z := (Finset.mem_erase.mp hi).1
    exact (disjoint_comm (hs i).1 hm (by simp [h])).add_left
      (disjoint_comm (hs i).2 hm (by simp [Ne.symm h,hz]))
  refine ⟨S z,R,?_,(sep _ (hs z).1).symm,hb,sep _ ha⟩
  have hid : (S z+D z)+R = H :=
    (Finset.add_sum_erase Finset.univ (fun i => S i + D i) (Finset.mem_univ z)).trans he.symm
  rw [← hid]
  abel

theorem hub_decay {α β J : ℝ} (hal : 1 ≤ α) (hj : 0 ≤ J)
    (hh : H.IsHermitian) (chain : HubChain α J H)
    {x y : Fin n} (hxy : x ≠ y) (ha : IsUnitObservable x A) (hb : IsUnitObservable y B)
    (t : ℝ) :
    thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t)
      ≤ 8*J / siteDistance x y * |t| := by
  obtain ⟨o,S,D,he,hs,hd⟩ := chain
  have hr : 0 < siteDistance x y := lt_of_lt_of_le zero_lt_one (dist_ge_one hxy)
  have tri : siteDistance x y ≤ siteDistance x o + siteDistance y o := by
    rw [dist_symm y o]
    unfold siteDistance
    exact abs_sub_le _ _ _
  obtain ⟨z,hz,far⟩ : ∃ z, (z = x ∨ z = y) ∧ siteDistance x y ≤ 2*siteDistance z o := by
    rcases le_total (siteDistance x o) (siteDistance y o) with h|h
    · exact ⟨y,Or.inr rfl,by linarith⟩
    · exact ⟨x,Or.inl rfl,by linarith⟩
  have zo : z ≠ o := by
    intro h
    rw [h] at far
    have zz : siteDistance o o = 0 := by simp [siteDistance]
    linarith
  have sep : ∃ X Y : SpinMatrix n d, H-D z = X+Y ∧ Commute X Y ∧ Commute X B ∧ Commute Y A := by
    rcases hz with hx|hy
    · subst z
      exact isolate_leaf zo S D he hs ha.1 (disjoint_comm (hs _).1 hb.1 (by simp [hxy]))
    · subst z
      obtain ⟨X,Y,h1,h2,h3,h4⟩ := isolate_leaf zo S D he hs hb.1
        (disjoint_comm (hs _).1 ha.1 (by simp [Ne.symm hxy]))
      exact ⟨Y,X,h1.trans (add_comm _ _),h2.symm,h4,h3⟩
  have cut := cut_bound hh (hh.sub (hd z zo).1) ha.2.2 hb.2.2 (different_sites hxy ha hb) sep β t
  rw [sub_sub_cancel] at cut
  refine cut.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hz1 := dist_ge_one zo
  have hp := Real.rpow_le_rpow_of_exponent_le hz1 (show -α ≤ -1 by linarith)
  rw [Real.rpow_neg_one] at hp
  have hbound := (hd z zo).2.trans (mul_le_mul_of_nonneg_left hp hj)
  rw [← div_eq_mul_inv] at hbound
  have hm := (le_div_iff₀ (by linarith : 0 < siteDistance z o)).mp hbound
  apply (le_div_iff₀ hr).mpr
  linarith [mul_le_mul_of_nonneg_left far (norm_nonneg (D z))]

theorem hub_window (d : ℕ) (α β J ε : ℝ)
    (ha : 1 ≤ α) (hj : 0 ≤ J) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        HubChain α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  let c := ε / (8*(J+1))
  have c0 : 0 < c := by unfold c; positivity
  refine ⟨c,c0,?_⟩
  intro n H hh hc x y hxy A B ho hp t ht
  have hr : 0 < siteDistance x y := lt_of_lt_of_le zero_lt_one (dist_ge_one hxy)
  refine (hub_decay ha hj hh.1 hc hxy ho hp t).trans ?_
  calc
    _ ≤ 8*J / siteDistance x y * (c*siteDistance x y) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 8*J*c := by field_simp
    _ ≤ ε := by
      have ht' : c * (8*(J+1)) = ε := div_mul_cancel₀ _ (by positivity)
      linarith

end SpinCut
end
