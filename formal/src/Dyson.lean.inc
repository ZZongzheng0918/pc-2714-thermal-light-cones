open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

section Dyson
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (L : ℝ → E →L[ℝ] E) (v : E)

def iterateTerm : ℕ → ℝ → E
  | 0 => fun _ => v
  | k+1 => fun t => ∫ s in (0:ℝ)..t, L s (iterateTerm k s)

omit [CompleteSpace E] in
theorem term_at_zero (k : ℕ) : iterateTerm L v (k+1) 0 = 0 := by
  simp [iterateTerm]

variable {L} (hc : Continuous L)
include hc

theorem term_cont (k : ℕ) : Continuous (iterateTerm L v k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have h := hc.clm_apply ih
    exact continuous_iff_continuousAt.mpr fun t =>
      (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
        h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).continuousAt

theorem term_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (iterateTerm L v (k+1)) (L t (iterateTerm L v k t)) t := by
  have h := hc.clm_apply (term_cont v hc k)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem term_bound {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ t : ℝ, |t| ≤ 2 → ‖L t‖ ≤ M) (k : ℕ) (t : ℝ) (ht : |t| ≤ 2) :
    ‖iterateTerm L v k t‖ ≤ ((1/2:ℝ)^k * ‖v‖) * Real.exp (2*M*|t|) := by
  induction k generalizing t with
  | zero =>
    simp only [iterateTerm,pow_zero,one_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))
  | succ k ih =>
    obtain ⟨σ,hσ,st⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * |t| = t := by
      rcases le_total 0 t with h|h
      · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h]⟩
      · exact ⟨-1,by norm_num,by rw [abs_of_nonpos h]; ring⟩
    let F := fun u => iterateTerm L v (k+1) (σ*u)
    let G := fun u => σ • L (σ*u) (iterateTerm L v k (σ*u))
    let c := (1/2:ℝ)^(k+1) * ‖v‖
    have hd (u : ℝ) : HasDerivAt F (G u) u := by
      have ds : HasDerivAt (fun w : ℝ => σ*w) σ u := by
        simpa using (hasDerivAt_id' u).const_mul σ
      exact (term_deriv v hc k _).scomp u ds
    have hi : ‖F 0‖ ≤ c * Real.exp (2*M*0) := by
      simp only [F,mul_zero,term_at_zero,norm_zero]
      unfold c
      positivity
    have de (u : ℝ) : HasDerivAt (fun y => c * Real.exp (2*M*y))
        (c * (Real.exp (2*M*u) * (2*M))) u := by
      simpa using (((hasDerivAt_id' u).const_mul (2*M)).exp.const_mul c)
    have rate (u : ℝ) (hu : u ∈ Set.Ico 0 |t|) :
        ‖G u‖ ≤ c * (Real.exp (2*M*u) * (2*M)) := by
      have a : |σ*u| = u := by rw [abs_mul,hσ,one_mul,abs_of_nonneg hu.1]
      have b : |σ*u| ≤ 2 := a.le.trans (hu.2.le.trans ht)
      unfold G
      rw [norm_smul,Real.norm_eq_abs,hσ,one_mul]
      refine ((L _).le_opNorm _).trans ((mul_le_mul (hb _ b) (ih _ b)
        (norm_nonneg _) hm).trans ?_)
      rw [a]
      unfold c
      rw [pow_succ]
      exact le_of_eq (by ring)
    have he : ‖F |t|‖ ≤ c * Real.exp (2*M*|t|) :=
      image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).hasDerivWithinAt) hi de rate ⟨abs_nonneg t,le_rfl⟩
    unfold F at he
    rwa [st] at he

/-- A global Picard series on a neighborhood of the closed parameter interval.
    The geometric majorant needs no smallness condition on the generator. -/
theorem linear_solution :
    ∃ S : ℝ → E, S 0 = v ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt S (L t (S t)) t := by
  obtain ⟨K,hk⟩ := (isCompact_Icc (a:=(-2:ℝ)) (b:=2)).exists_bound_of_continuousOn hc.continuousOn
  let M := |K|
  have hm : 0 ≤ M := abs_nonneg _
  have hb (t : ℝ) (ht : |t| ≤ 2) : ‖L t‖ ≤ M :=
    (hk t (abs_le.mp ht)).trans (le_abs_self K)
  let b := fun k : ℕ => ((1/2:ℝ)^k * ‖v‖) * Real.exp (2*M*2)
  have sb : Summable b :=
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_right ‖v‖).mul_right _
  have maj (k : ℕ) (t : ℝ) (ht : |t| ≤ 2) : ‖iterateTerm L v k t‖ ≤ b k :=
    (term_bound v hc hm hb k t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by positivity))) (by positivity))
  let S := fun t => v + ∑' k, iterateTerm L v (k+1) t
  refine ⟨S,by simp [S,term_at_zero],?_⟩
  intro t ht
  have ha : t ∈ Set.Ioo (-2:ℝ) 2 :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have sum : Summable (fun k => iterateTerm L v k t) :=
    .of_norm_bounded sb (fun k => maj k t (abs_lt.mpr ha).le)
  have eq : S t = ∑' k, iterateTerm L v k t := sum.tsum_eq_zero_add.symm
  rw [eq,(L t).map_tsum sum]
  refine HasDerivAt.const_add v (hasDerivAt_tsum_of_isPreconnected
    (g:=fun k => iterateTerm L v (k+1)) (g':=fun k y => L y (iterateTerm L v k y))
    (sb.mul_left M) isOpen_Ioo isPreconnected_Ioo (fun k y _ => term_deriv v hc k y)
    ?_ ha ((summable_nat_add_iff 1).mpr sum) ha)
  intro k y hy
  have h := (abs_lt.mpr hy).le
  exact ((L y).le_opNorm _).trans (mul_le_mul (hb _ h) (maj k y h) (norm_nonneg _) hm)

end Dyson

end SpinCut
end
