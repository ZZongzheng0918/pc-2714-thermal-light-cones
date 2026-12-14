open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

def heatOp (β : ℝ) (H : SpinMatrix n d) := exp ((-(β:ℂ)/2) • H)

theorem bridge_entry (hh : H.IsHermitian) (A : SpinMatrix n d) (β s : ℝ)
    (i j : Config n d) :
    basisMap hh (bridge ((-(β:ℂ)/2) • H) ((-(β:ℂ)/2) • A) 0 s) i j =
    (Complex.exp ((-(β:ℂ)/2) * hh.eigenvalues i) * basisMap hh A i j * (-(β:ℂ)/2)) *
      Complex.exp (s*((β:ℂ)/2 * (↑(hh.eigenvalues i-hh.eigenvalues j):ℂ))) := by
  unfold bridge
  rw [zero_smul,add_zero,← smul_assoc,← smul_assoc,map_mul,map_mul,exp_basis,exp_basis,
      map_smul,mul_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
  rw [mul_right_comm _ (_ * _),← Complex.exp_add]
  have q : ((1:ℂ)-s)*(-(β:ℂ)/2)*hh.eigenvalues i + (s:ℂ)*(-(β:ℂ)/2)*hh.eigenvalues j =
      (-(β:ℂ)/2)*hh.eigenvalues i + (s:ℂ)*((β:ℂ)/2 * (hh.eigenvalues i-hh.eigenvalues j)) := by ring
  rw [q,Complex.exp_add]
  ring

theorem bridge_response {β : ℝ} {f : ℝ → ℂ} (hf : HeatFilter β f)
    (hh : H.IsHermitian) (A : SpinMatrix n d) :
    (∫ s in (0:ℝ)..1, bridge ((-(β:ℂ)/2) • H) ((-(β:ℂ)/2) • A) 0 s) =
      average f H A * heatOp β H + heatOp β H * average f H A := by
  apply (basisMap hh).injective
  rw [map_add,map_mul,map_mul,heatOp,heat_basis]
  ext i j : 1
  rw [Matrix.add_apply,mul_diagonal,diagonal_mul,avg_basis hf.int hh]
  let L := LinearMap.toContinuousLinearMap
    ((Matrix.entryLinearMap ℂ ℂ i j).comp (basisMap hh).toLinearEquiv.toLinearMap)
  change L (∫ s in (0:ℝ)..1, bridge _ _ 0 s) = _
  rw [← L.intervalIntegral_comp_comm ((bridge_fixed _ _ _).intervalIntegrable 0 1)]
  change (∫ s in (0:ℝ)..1, basisMap hh (bridge _ _ 0 s) i j) = _
  simp_rw [bridge_entry hh]
  rw [intervalIntegral.integral_const_mul,mul_assoc _ (-(β:ℂ)/2),← hf.law]
  have gap : Complex.exp ((-(β:ℂ)/2)*hh.eigenvalues j) =
      Complex.exp ((-(β:ℂ)/2)*hh.eigenvalues i) *
      Complex.exp ((β:ℂ)/2 * (↑(hh.eigenvalues i-hh.eigenvalues j):ℂ)) := by
    rw [← Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  rw [gap]
  ring

theorem heat_scaled (hh : H.IsHermitian) (β : ℝ) :
    ∃ c : ℂ, c ≠ 0 ∧ omega β H = c • heatOp β H := by
  cases isEmpty_or_nonempty (Config n d) with
  | inl h =>
    refine ⟨1,one_ne_zero,?_⟩
    ext i j : 1
    exact isEmptyElim i
  | inr h =>
    let U := star hh.eigenvectorUnitary
    have tr (V : SpinMatrix n d) : trace (basisMap hh V) = trace V := by
      change trace ((U : SpinMatrix n d) * V * star (U : SpinMatrix n d)) = _
      rw [trace_mul_comm,← mul_assoc,Unitary.coe_star_mul_self U,one_mul]
    have hz : 0 < (trace (exp ((-(β:ℂ)) • H))).re := by
      rw [← tr,exp_basis hh,trace_diagonal,Complex.re_sum]
      apply Finset.sum_pos _ Finset.univ_nonempty
      intro i _
      rw [← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.ofReal_re]
      exact Real.exp_pos _
    unfold omega gibbsQuarter heatOp
    dsimp only
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,← Matrix.exp_add_of_commute _ _ (Commute.refl _),
        ← add_smul,show -(β:ℂ)/4 + -(β:ℂ)/4 = -(β:ℂ)/2 by ring]
    refine ⟨_,?_,rfl⟩
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hz _).ne')
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hz _).ne')

end SpinCut
end
