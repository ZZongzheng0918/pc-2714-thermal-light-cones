open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
open Filter Topology
open scoped Real

/-- Symmetric pairing about the half integer. The boundary term is kept
    explicitly until the finite sum is evaluated. -/
theorem cot_shift {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      (1 / (z - ((k:ℂ)+1)) + 1 / (z + k))) atTop
      (𝓝 ((π:ℂ) * Complex.cot (π*z))) := by
  have h := (summable_cotTerm hz).hasSum.tendsto_sum_nat
  have e (N : ℕ) :
      (∑ k ∈ Finset.range N, (1 / (z - ((k:ℂ)+1)) + 1 / (z + k))) =
        (∑ k ∈ Finset.range N, cotTerm z k) + 1/z - 1 / (z + N) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,Finset.sum_range_succ]
      unfold cotTerm
      push_cast
      ring
  have hb : Tendsto (fun N : ℕ => 1 / (z + N)) atTop (𝓝 0) := by
    simp only [one_div]
    apply tendsto_inv₀_cobounded.comp
    apply tendsto_norm_atTop_iff_cobounded.mp
    refine tendsto_atTop_mono (f:=fun n : ℕ => z.re + n) ?_
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    intro n
    simpa using (le_abs_self (z+n).re).trans (Complex.abs_re_le_norm (z+n))
  simp_rw [e]
  have q := (h.add_const (1/z)).sub hb
  have law : (∑' k, cotTerm z k) = (π:ℂ)*Complex.cot (π*z) - 1/z := (cot_series_rep' hz).symm
  rwa [law,sub_add_cancel,sub_zero] at q

def halfPole (r x : ℝ) : ℂ := 1/2 - Complex.I * (↑(x/r):ℂ)

theorem pole_off (r x : ℝ) : halfPole r x ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨m,hm⟩
  have h := congrArg Complex.re hm
  norm_num [halfPole,Complex.div_re,Complex.normSq_apply] at h
  have h₂ : (2:ℝ)*m = 1 := by linarith
  have h₃ : (2:ℤ)*m = 1 := by exact_mod_cast h₂
  omega

end SpinCut
end
