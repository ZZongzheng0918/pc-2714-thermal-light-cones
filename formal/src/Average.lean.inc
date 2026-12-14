open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

def Remote (R : Finset (Fin n)) (x : Fin n) (r : ℝ) : Prop :=
  ∀ z : Fin n, ¬(z ∈ R ↔ x ∈ R) → r ≤ siteDistance x z

theorem reverse_comm (hh : H.IsHermitian) (A K : SpinMatrix n d) (t : ℝ) :
    ‖A*heisenberg H K t-heisenberg H K t*A‖ =
      ‖heisenberg H A (-t)*K-K*heisenberg H A (-t)‖ := by
  have flip : rot H (-t) = (rot H t)ᴴ := by
    rw [rot_star hh,rot,neg_smul,smul_neg]
  rw [← spin_norm hh (-t) (A*heisenberg H K t-heisenberg H K t*A)]
  rw [rot_rotate hh,rot_rotate hh,rot_rotate hh,flip,conjTranspose_conjTranspose]
  let U := rot H t
  have unit : Uᴴ*U = 1 := (rot_unitary hh t).1
  apply congrArg norm
  change Uᴴ*(A*(U*K*Uᴴ)-(U*K*Uᴴ)*A)*U = Uᴴ*A*U*K-K*(Uᴴ*A*U)
  simp only [mul_sub,sub_mul,mul_assoc]
  rw [unit, mul_one,← mul_assoc Uᴴ U,unit,one_mul]

/-- The distant probe can be evolved by a *different* Hamiltonian D,
    in particular by any point of the affine interpolation at the cut. -/
theorem crossing_locality (α J T ε : ℝ) (ha : 2 < α) (hj : 0 ≤ J) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (n d : ℕ) (H D A : SpinMatrix n d) (P : Bonds α J H)
      (R : Finset (Fin n)) (x : Fin n),
      (∃ b : ℕ, Straight R b) → Remote R x r →
      IsPowerLawHamiltonian α J D → IsUnitObservable x A →
      ∀ t : ℝ, |t| ≤ T →
        ‖A*heisenberg D (H - (deleteEdges P hj R).D) t -
         heisenberg D (H - (deleteEdges P hj R).D) t*A‖ ≤ ε := by
  let γ := (2+α)/2
  have hg : 2 < γ := by unfold γ; linarith
  have hga : γ < α := by unfold γ; linarith
  have ps := series_nonneg γ
  let δ := ε/(J*edgeSeries γ+1)
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨r,rp,probe⟩ := uniform_edge_lr α γ J T δ hg hga hj dp
  refine ⟨r,rp,?_⟩
  rintro n d H D A P R x ⟨b,st⟩ hx hh hA t ht
  rw [reverse_comm hh.1,edge_difference]
  have cost : δ*J*edgeSeries γ ≤ ε := by
    have eq : δ*(J*edgeSeries γ+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  apply le_trans _ cost
  apply le_trans _ (mul_le_mul_of_nonneg_left (edge_mass st hg)
    (by positivity : 0 ≤ δ*J))
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j h
  obtain ⟨lt,cross⟩ := (Finset.mem_filter.mp h).2
  have far : r ≤ siteDistance x i ∨ r ≤ siteDistance x j := by
    by_cases l : i ∈ R ↔ x ∈ R
    · exact Or.inr (hx j (fun r => cross (l.trans r.symm)))
    · exact Or.inl (hx i l)
  exact probe n d D A (P.q i j) x i j hh hA lt (P.pair i j lt).1
    (P.pair i j lt).2.1 far (-t) (by rwa [abs_neg])

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

open Filter Topology

/-- A single time cutoff works simultaneously in all finite dimensions. -/
theorem kernel_tolerance (f : ℝ → ℂ) (hf : Integrable f) (M ε : ℝ)
    (hm : 0 ≤ M) (he : 0 < ε) :
    ∃ T δ : ℝ, 0 < δ ∧ ∀ (n d : ℕ) (g : ℝ → SpinMatrix n d),
      (∀ t, ‖g t‖ ≤ M) → (∀ t, |t| ≤ T → ‖g t‖ ≤ δ) →
        ‖∫ t : ℝ, f t • g t‖ ≤ ε := by
  let b (t : ℝ) := ‖f t‖*M
  let tail (k : ℕ) := {t : ℝ | (k:ℝ) < |t|}
  let F (k : ℕ) := (tail k).indicator b
  have hb : Integrable b := hf.norm.mul_const M
  have hi (k : ℕ) : Integrable (F k) :=
    hb.indicator (measurableSet_lt measurable_const measurable_id.abs)
  have hlim : Tendsto (fun k => ∫ t, F k t) atTop (𝓝 (∫ _t : ℝ, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (F:=F) (f:=fun _ => 0)
      b (fun k => (hi k).aestronglyMeasurable) hb
    · intro k
      refine Eventually.of_forall fun t => ?_
      have hp : 0 ≤ b t := mul_nonneg (norm_nonneg _) hm
      rw [Real.norm_eq_abs]
      by_cases h : t ∈ tail k
      · rw [show F k t = b t from Set.indicator_of_mem h _, abs_of_nonneg hp]
      · rw [show F k t = 0 from Set.indicator_of_notMem h _, abs_zero]
        exact hp
    · refine Eventually.of_forall fun t => ?_
      obtain ⟨l,hl⟩ := exists_nat_gt |t|
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop l] with k hk
      have h : t ∉ tail k := not_lt.mpr (hl.le.trans (by exact_mod_cast hk))
      exact (Set.indicator_of_notMem h b).symm
  rw [integral_zero] at hlim
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε/2))).exists
  let μ := ∫ t, ‖f t‖
  have hp : 0 ≤ μ := integral_nonneg (fun _ => norm_nonneg _)
  let δ := (ε/2)/(μ+1)
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨k,δ,dp,?_⟩
  intro n d g far near
  refine (norm_integral_le_of_norm_le ((hf.norm.mul_const δ).add (hi k)) ?_).trans ?_
  · refine Eventually.of_forall fun t => ?_
    rw [norm_smul,Pi.add_apply]
    by_cases h : |t| ≤ (k:ℝ)
    · have h' : t ∉ tail k := not_lt.mpr h
      rw [show F k t = 0 from Set.indicator_of_notMem h' _,add_zero]
      exact mul_le_mul_of_nonneg_left (near t h) (norm_nonneg _)
    · have h' : t ∈ tail k := lt_of_not_ge h
      rw [show F k t = b t from Set.indicator_of_mem h' _]
      exact (mul_le_mul_of_nonneg_left (far t) (norm_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))
  · simp only [Pi.add_apply]
    rw [integral_add (hf.norm.mul_const δ) (hi k),integral_mul_const]
    change μ*δ + (∫ t, F k t) ≤ ε
    have eq : δ*(μ+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

def average (f : ℝ → ℂ) (D K : SpinMatrix n d) : SpinMatrix n d :=
  ∫ t : ℝ, f t • heisenberg D K t

theorem average_comm (f : ℝ → ℂ) (hf : Integrable f)
    (D K A : SpinMatrix n d) (hd : D.IsHermitian) :
    A * average f D K - average f D K * A =
      ∫ t : ℝ, f t • (A * heisenberg D K t - heisenberg D K t * A) := by
  have hc : Continuous (fun t : ℝ => heisenberg D K t) :=
    continuous_iff_continuousAt.mpr (fun t => (flow_deriv D K t).continuousAt)
  have hi : Integrable (fun t : ℝ => f t • heisenberg D K t) := by
    refine (integrable_norm_iff (f:=fun t : ℝ => f t • heisenberg D K t) (hf.aestronglyMeasurable.smul hc.aestronglyMeasurable)).mp ?_
    simp_rw [norm_smul,spin_norm hd]
    exact hf.norm.mul_const _
  let C : SpinMatrix n d →L[ℂ] SpinMatrix n d :=
    LinearMap.toContinuousLinearMap
      { toFun := fun V => A*V-V*A
        map_add' := by intro V W; rw [mul_add,add_mul,add_sub_add_comm]
        map_smul' := by intro c V; rw [mul_smul_comm,smul_mul_assoc,← smul_sub]; rfl }
  change C (average f D K) = _
  rw [average,← C.integral_comp_comm hi]
  simp_rw [map_smul]
  rfl

theorem averaged_locality (α J : ℝ) (f : ℝ → ℂ) (hf : Integrable f)
    (ha : 2 < α) (hj : 0 ≤ J) (ε : ℝ) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (n d : ℕ) (H D A : SpinMatrix n d) (P : Bonds α J H)
      (R : Finset (Fin n)) (x : Fin n),
      (∃ b : ℕ, Straight R b) → Remote R x r →
      IsPowerLawHamiltonian α J D → IsUnitObservable x A →
      ‖A*average f D (H - (deleteEdges P hj R).D) -
        average f D (H - (deleteEdges P hj R).D)*A‖ ≤ ε := by
  have ps := series_nonneg α
  obtain ⟨T,δ,hδ,bound⟩ := kernel_tolerance f hf (2*(J*edgeSeries α)) ε (by positivity) he
  obtain ⟨r,rp,far⟩ := crossing_locality α J T δ ha hj hδ
  refine ⟨r,rp,?_⟩
  intro n d H D A P R x straight remote hh hA
  rw [average_comm f hf _ _ _ hh.1]
  apply bound n d _ _ (far n d H D A P R x straight remote hh hA)
  intro t
  obtain ⟨b,s⟩ := straight
  apply (layer_comm _ _).trans
  rw [hA.2.2,mul_one,spin_norm hh.1]
  exact mul_le_mul_of_nonneg_left (edge_norm P ha hj s) (by norm_num)

end SpinCut
end
