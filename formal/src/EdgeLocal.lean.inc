open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

variable {m w : ℕ} {α γ J : ℝ}

/-- If one endpoint is far from x and the edge is short, both endpoints
    are in a single exterior half-chain. -/
theorem pair_exterior {x i j : Fin n} (D : ℝ)
    (hi : 2*D ≤ siteDistance x i ∨ 2*D ≤ siteDistance x j)
    (hs : siteDistance i j < D) (hgap : (m:ℝ)*w < D) :
    ∃ M : Mesh n m w, x ∉ M.R 0 ∧ i ∈ M.R m ∧ j ∈ M.R m := by
  unfold siteDistance at hi hs
  rw [abs_lt] at hs
  have cases : ((x.val:ℝ)+m*w < i.val ∧ (x.val:ℝ)+m*w < j.val) ∨
      ((i.val:ℝ)+m*w < x.val ∧ (j.val:ℝ)+m*w < x.val) := by
    rcases hi with h|h <;> rcases le_abs.mp h with hh|hh
    · right; constructor <;> linarith
    · left; constructor <;> linarith
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  rcases cases with ⟨e,f⟩|⟨e,f⟩
  · refine ⟨forwards n m w x.val,by simp [forwards],?_⟩
    simp only [forwards,Finset.mem_filter,Finset.mem_univ,true_and,le_refl]
    exact ⟨by exact_mod_cast e,by exact_mod_cast f⟩
  · refine ⟨backwards n m w x.val,by simp [backwards],?_⟩
    simp only [backwards,Finset.mem_filter,Finset.mem_univ,true_and,le_refl]
    exact ⟨by exact_mod_cast e,by exact_mod_cast f⟩

theorem mesh_homogeneous (M : Mesh n m w) (hw : 0 < w)
    (hg : 2 < γ) (hga : γ ≤ α) (hj : 0 ≤ J)
    (hh : IsPowerLawHamiltonian α J H) (ha : ‖A‖ = 1)
    (hin : Away (M.R 0) A) (hout : Within (M.R m) B) (t : ℝ) :
    ‖heisenberg H A t * B - B * heisenberg H A t‖ ≤
      (4*((m:ℝ)+1)*(J*(w:ℝ)^(γ-α)*edgeSeries γ)*|t| +
      2*Real.exp (4*(J*edgeSeries α)*Real.exp 1*|t|-((m:ℝ)+1))) * ‖B‖ := by
  by_cases hb : B = 0
  · simp [hb]
  have hp : 0 < ‖B‖ := norm_pos_iff.mpr hb
  have ho : Within (M.R m) (‖B‖⁻¹ • B) :=
    fun Y hy => (hout Y hy).smul_right _
  have hu : ‖‖B‖⁻¹ • B‖ = 1 := by
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hp,inv_mul_cancel₀ hp.ne']
  have h := mesh_bound M (by exact_mod_cast hw) hg hga hj hh ha hu hin ho t
  rw [mul_smul_comm,smul_mul_assoc,← smul_sub,norm_smul,norm_inv,Real.norm_eq_abs,
    abs_of_pos hp,inv_mul_le_iff₀ hp] at h
  exact h.trans_eq (mul_comm _ _)

theorem uniform_edge_lr (α γ J T ε : ℝ) (hg : 2 < γ) (hga : γ < α)
    (hj : 0 ≤ J) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (n d : ℕ) (H A Q : SpinMatrix n d) (x i j : Fin n),
    IsPowerLawHamiltonian α J H → IsUnitObservable x A → i < j →
    SupportedOn {i,j} Q → ‖Q‖ ≤ J * siteDistance i j ^ (-α) →
    R ≤ siteDistance x i ∨ R ≤ siteDistance x j →
    ∀ t : ℝ, |t| ≤ T →
      ‖heisenberg H A t * Q - Q * heisenberg H A t‖ ≤ ε * J * siteDistance i j ^ (-γ) := by
  let v := 4*(J*edgeSeries α)*Real.exp 1
  have hp : 0 < α-γ := by linarith
  obtain ⟨L,hl,scale⟩ := mesh_scales (J*edgeSeries γ) v (α-γ) ε
    (mul_nonneg hj (series_nonneg _)) hp he
  let a := (2/ε)^(1/(α-γ))
  have ap : 0 < a := by unfold a; positivity
  have ea : a^(γ-α) = ε/2 := by
    rw [← neg_sub α γ,Real.rpow_neg ap.le]
    unfold a
    rw [← Real.rpow_mul (by positivity),div_mul_cancel₀ _ hp.ne',Real.rpow_one,inv_div]
  let b := L*(1+|T|)^(1+2/(α-γ))
  let D := a+b+1
  have bp : 0 < b := by unfold b; positivity
  have dp : 0 < D := by unfold D; positivity
  refine ⟨2*D,by positivity,?_⟩
  intro n d H A Q x i j hh ha hij supp hq far t ht
  by_cases big : D ≤ siteDistance i j
  · have hw := long_weight ap hga.le (show a ≤ siteDistance i j by unfold D at big; linarith)
    rw [ea] at hw
    have bd := layer_comm (heisenberg H A t) Q
    rw [spin_norm hh.1,ha.2.2] at bd
    linarith [mul_le_mul_of_nonneg_left hw hj]
  · obtain ⟨m,w,hw,hgap,bound⟩ := scale t
    have gap : (m:ℝ)*w < D := by
      have ht' := ht.trans (le_abs_self T)
      have le : (m:ℝ)*w ≤ b := hgap.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith : 1+|t| ≤ 1+|T|) (by positivity)) hl.le)
      unfold D
      linarith
    obtain ⟨M,hx,hi,hj'⟩ := pair_exterior D far (lt_of_not_ge big) gap
    have sub : ({i,j} : Finset (Fin n)) ⊆ M.R m := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact hi
      · exact hj'
    have h := mesh_homogeneous M hw hg hga.le hj hh ha.2.2
      (away_of_disjoint (by simp [hx]) ha.1) (within_of_subset sub supp) t
    rw [neg_sub,mul_right_comm J (edgeSeries γ)] at bound
    have hpow := Real.rpow_le_rpow_of_exponent_le (dist_ge_one hij.ne)
      (show -α ≤ -γ by linarith)
    rw [mul_assoc ε J]
    exact h.trans (mul_le_mul bound
      (hq.trans (mul_le_mul_of_nonneg_left hpow hj)) (norm_nonneg _) he.le)

end SpinCut
end
