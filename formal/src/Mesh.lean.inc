open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

variable {α γ J w : ℝ} {m : ℕ}

theorem comm_sub_le (B P Q : SpinMatrix n d) (hb : ‖B‖ = 1) :
    ‖P*B-B*P‖ ≤ 2*‖P-Q‖ + ‖Q*B-B*Q‖ := by
  have eq : P*B-B*P = ((P-Q)*B-B*(P-Q))+(Q*B-B*Q) := by
    rw [sub_mul,mul_sub]
    abel
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add (comm_estimate _ _ hb) le_rfl)

/-- A bound on the physical, untruncated dynamics. Only edges crossing
    the selected cuts are trimmed. No total-volume factor occurs. -/
theorem mesh_bound (M : Mesh n m w) (hw : 0 < w)
    (hg : 2 < γ) (hga : γ ≤ α) (hj : 0 ≤ J)
    (hh : IsPowerLawHamiltonian α J H) (ha : ‖A‖ = 1) (hb : ‖B‖ = 1)
    (hin : Away (M.R 0) A) (hout : Within (M.R m) B) (t : ℝ) :
    ‖heisenberg H A t * B - B * heisenberg H A t‖ ≤
      4*((m:ℝ)+1)*(J*w^(γ-α)*edgeSeries γ)*|t| +
      2*Real.exp (4*(J*edgeSeries α)*Real.exp 1*|t|-((m:ℝ)+1)) := by
  obtain ⟨P⟩ := choose_bonds hh
  obtain ⟨F⟩ := mesh_layers P M (hg.trans_le hga) hj hin hout
  have herm := total_herm (trimBonds P M hj)
  apply (comm_sub_le B _ (heisenberg (trimmed P M) A t) hb).trans
  refine add_le_add ?_ ?_
  · have diff := generator_stability hh.1 herm ha t
    linarith [mul_le_mul_of_nonneg_right (trim_error P M hw hj hg hga) (abs_nonneg t)]
  · have hab := hout _ (fun T h => hin T (h.trans (M.nested (Nat.zero_le _))))
    have h := layer_decay F ha (v:=4*(J*edgeSeries α)*Real.exp 1) (l:=1)
      (by exact le_of_eq (by ring)) m t
    rw [F.last,one_mul] at h
    have hc := (stays F.outside.symm hab.symm t).symm
    apply (comm_sub_le B _ (heisenberg (F.X m) A t) hb).trans
    rw [hc.eq,sub_self,norm_zero,add_zero]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

variable {m w : ℕ}

/-- Increasing cuts for a probe to the right. -/
def forwards (n m w p : ℕ) : Mesh n m w where
  R := fun k => Finset.univ.filter (fun i : Fin n => k ≤ m ∧ p+k*w < i.val)
  nested := by
    intro i j hij z hz
    simp only [Finset.mem_filter] at *
    have hu := Nat.mul_le_mul_right w hij
    exact ⟨hz.1,by omega⟩
  last := by simp
  line := by
    intro k
    by_cases h : k ≤ m
    · refine ⟨p+k*w+1,?_⟩
      intro i j hij hr
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hr
      omega
    · exact ⟨0,by intro i j _ hr; simp [h] at hr⟩
  gap := by
    intro k i j hi hj
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Nat.succ_mul] at hi hj
    have he : (i.val:ℝ)+w ≤ (j.val:ℝ) := by
      exact_mod_cast (show i.val+w ≤ j.val by omega)
    unfold siteDistance
    linarith [neg_le_abs ((i.val:ℝ)-j.val)]

/-- Decreasing cuts handle the reverse orientation without switching
    the physical probes or assuming a reflection symmetry of H. -/
def backwards (n m w p : ℕ) : Mesh n m w where
  R := fun k => Finset.univ.filter (fun i : Fin n => k ≤ m ∧ i.val+k*w < p)
  nested := by
    intro i j hij z hz
    simp only [Finset.mem_filter] at *
    have hu := Nat.mul_le_mul_right w hij
    exact ⟨hz.1,by omega⟩
  last := by simp
  line := by
    intro k
    by_cases h : k ≤ m
    · refine ⟨p-k*w,?_⟩
      intro i j hij hr
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hr
      omega
    · exact ⟨0,by intro i j _ hr; simp [h] at hr⟩
  gap := by
    intro k i j hi hj
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Nat.succ_mul] at hi hj
    have he : (j.val:ℝ)+w ≤ (i.val:ℝ) := by
      exact_mod_cast (show j.val+w ≤ i.val by omega)
    unfold siteDistance
    linarith [le_abs_self ((i.val:ℝ)-j.val)]

theorem between_probes {x y : Fin n} (h : (m:ℝ)*w < siteDistance x y) :
    ∃ M : Mesh n m w, x ∉ M.R 0 ∧ y ∈ M.R m := by
  unfold siteDistance at h
  rcases lt_abs.mp h with h|h
  · refine ⟨backwards n m w x.val,by simp [backwards],?_⟩
    have e : (y.val:ℝ)+m*w < x.val := by linarith
    simpa [backwards] using (show y.val+m*w < x.val by exact_mod_cast e)
  · refine ⟨forwards n m w x.val,by simp [forwards],?_⟩
    have e : (x.val:ℝ)+m*w < y.val := by linarith
    simpa [forwards] using (show x.val+m*w < y.val by exact_mod_cast e)

/-- Arbitrary power-law chains, arbitrary β, either ordering of the sites.
    Parameters m and w can be chosen after seeing the separation and time. -/
theorem thermal_mesh {α γ J : ℝ} (hw : 0 < w)
    (hg : 2 < γ) (hga : γ ≤ α) (hj : 0 ≤ J) (hh : IsPowerLawHamiltonian α J H)
    {x y : Fin n} (ha : IsUnitObservable x A) (hb : IsUnitObservable y B)
    (hgap : (m:ℝ)*w < siteDistance x y) (β t : ℝ) :
    thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤
      4*((m:ℝ)+1)*(J*(w:ℝ)^(γ-α)*edgeSeries γ)*|t| +
      2*Real.exp (4*(J*edgeSeries α)*Real.exp 1*|t|-((m:ℝ)+1)) := by
  obtain ⟨M,hx,hy⟩ := between_probes hgap
  exact (thermal_le β hh.1 _).trans
    (mesh_bound M (by exact_mod_cast hw) hg hga hj hh ha.2.2 hb.2.2
      (away_of_disjoint (by simp [hx]) ha.1) (within_of_subset (by simpa using hy) hb.1) t)

end SpinCut
end
