open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut

section Duhamel
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

/-- Divided difference, with a continuous extension to zero increment. -/
def bridge (X Y : E) (h s : ℝ) :=
  exp ((1-s) • X) * Y * exp (s • (X + h • Y))

theorem bridge_cont (X Y : E) :
    Continuous (Function.uncurry (bridge X Y)) := by
  have ec : Continuous (exp : E → E) :=
    continuous_iff_continuousAt.mpr fun x => (exp_analytic (𝕂:=ℝ) x).continuousAt
  unfold Function.uncurry bridge
  apply Continuous.mul
  · apply Continuous.mul _ continuous_const
    exact ec.comp (show Continuous (fun x : ℝ × ℝ => (1-x.2) • X) by fun_prop)
  · exact ec.comp (show Continuous (fun x : ℝ × ℝ => x.2 • (X+x.1 • Y)) by fun_prop)

theorem bridge_fixed (X Y : E) (h : ℝ) :
    Continuous (bridge X Y h) :=
  (bridge_cont X Y).comp ((continuous_const (y:=h)).prodMk continuous_id)

theorem exp_diff (X Y : E) (h : ℝ) :
    exp (X+h • Y) - exp X = h • ∫ s in (0:ℝ)..1, bridge X Y h s := by
  let Z := X+h • Y
  let F := fun s : ℝ => exp ((1-s) • X) * exp (s • Z)
  have der (s : ℝ) : HasDerivAt F (h • bridge X Y h s) s := by
    have ds : HasDerivAt (fun t : ℝ => 1-t) (-1) s := (hasDerivAt_id' s).const_sub _
    have de := ((hasDerivAt_exp_smul_const X (1-s)).scomp s ds).mul
      (hasDerivAt_exp_smul_const' Z s)
    unfold F bridge
    change HasDerivAt _ (h • (exp ((1-s) • X) * Y * exp (s • Z))) _
    have a : -(1:ℝ) • (exp ((1-s) • X) * X) * exp (s • Z) +
        exp ((1-s) • X) * (Z * exp (s • Z)) =
        h • (exp ((1-s) • X) * Y * exp (s • Z)) := by
      simp only [neg_smul,one_smul,neg_mul,← mul_assoc]
      unfold Z
      simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,neg_add_cancel_left]
    rw [← a]
    exact de
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (f:=F) (f':=fun s => h • bridge X Y h s) (fun s _ => der s)
    (((continuous_const (y:=h)).smul (bridge_fixed X Y h)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul] at q
  simpa [F,Z] using q.symm

theorem exp_line (X Y : E) (u : ℝ) :
    HasDerivAt (fun t : ℝ => exp (X+t • Y))
      (∫ s in (0:ℝ)..1, bridge (X+u • Y) Y 0 s) u := by
  have hc : Continuous (fun h : ℝ => ∫ s in (0:ℝ)..1, bridge (X+u • Y) Y h s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (bridge_cont _ _) continuous_const
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hc.continuousWithinAt (x:=0) (s:={0}ᶜ)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := hh
  rw [add_smul,← add_assoc,exp_diff,inv_smul_smul₀ hn]

end Duhamel

end SpinCut
end
