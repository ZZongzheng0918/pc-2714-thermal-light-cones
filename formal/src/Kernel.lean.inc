open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
open Filter Topology
open scoped Real

def pitch (β : ℝ) := 4*π/β

theorem pitch_pos {β : ℝ} (hb : 0 < β) : 0 < pitch β := by unfold pitch; positivity

theorem pole_exp {β : ℝ} (_hb : 0 < β) (x : ℝ) :
    Complex.exp (2*π*Complex.I*halfPole (pitch β) x) =
      -Complex.exp ((β:ℂ)/2*x) := by
  have e : 2*π*Complex.I*halfPole (pitch β) x = π*Complex.I + (β:ℂ)/2*x := by
    unfold halfPole pitch
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [e,Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul]

theorem balance {β : ℝ} (hb : 0 < β) (x : ℝ) :
    (x:ℂ) * (response (bath (pitch β)) x * (1+Complex.exp ((β:ℂ)/2*x))) =
      1 - Complex.exp ((β:ℂ)/2*x) := by
  have h := response_cot (pitch_pos hb) x
  rw [Complex.cot_pi_eq_exp_ratio,pole_exp hb,sub_neg_eq_add] at h
  have hp : 1+Complex.exp ((β:ℂ)/2*x) ≠ 0 := by
    have a : 0 < 1+Real.exp (β/2*x) := by positivity
    have b := Complex.ofReal_ne_zero.mpr a.ne'
    push_cast at b
    exact b
  rw [← mul_div_assoc,div_eq_iff (mul_ne_zero Complex.I_ne_zero hp)] at h
  apply mul_left_cancel₀ (show (π:ℂ) ≠ 0 by positivity)
  calc
    _ = (-(π:ℂ)*Complex.I*x) * response (bath (pitch β)) x *
          (Complex.I*(1+Complex.exp ((β:ℂ)/2*x))) := by
      ring_nf
      simp [Complex.I_sq]
      ring
    _ = _ := by rw [← h]; ring

theorem response_cont {f : ℝ → ℂ} (hf : Integrable f) : Continuous (response f) := by
  refine continuous_of_dominated (F:=fun x t => f t * carrier x t) ?_ ?_ hf.norm ?_
  · intro x
    have h : Continuous (carrier x) := by unfold carrier; fun_prop
    exact hf.aestronglyMeasurable.mul h.aestronglyMeasurable
  · intro x
    exact Eventually.of_forall fun t => by rw [norm_mul,carrier_norm,mul_one]
  · exact Eventually.of_forall fun t => by unfold carrier; fun_prop

theorem bath_filter {β : ℝ} (hb : 0 < β) : HeatFilter β (bath (pitch β)) := by
  have hi := bath_int (pitch_pos hb)
  refine ⟨hi,fun t => by simp [bath],?_⟩
  let L := fun x : ℝ => response (bath (pitch β)) x * (1+Complex.exp ((β:ℂ)/2*x))
  let R := fun x : ℝ => (-(β:ℂ)/2) * ∫ s in (0:ℝ)..1, Complex.exp (s*((β:ℂ)/2*x))
  have cl : Continuous L := (response_cont hi).mul (by fun_prop)
  have cr : Continuous R := by
    have e : Continuous (Function.uncurry (fun x s : ℝ => Complex.exp (s*((β:ℂ)/2*x)))) := by
      unfold Function.uncurry
      fun_prop
    exact (continuous_const (y:=-(β:ℂ)/2)).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous e
        (continuous_const (y:=(1:ℝ))))
  suffices L = R from congrFun this
  apply Continuous.ext_on (dense_compl_singleton (0:ℝ)) cl cr
  intro x hx
  have hx' : x ≠ 0 := hx
  have hn : (β:ℂ)/2*x ≠ 0 := by exact mul_ne_zero (by positivity) (by exact_mod_cast hx')
  unfold L R
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hx')
  rw [balance hb]
  simp_rw [mul_comm _ ((β:ℂ)/2*x),integral_exp_mul_complex hn]
  simp only [Complex.ofReal_zero,Complex.ofReal_one,mul_one,mul_zero,Complex.exp_zero]
  field_simp
  ring

end SpinCut
end
