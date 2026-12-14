open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

def response (f : ℝ → ℂ) (x : ℝ) :=
  ∫ t : ℝ, f t * Complex.exp (Complex.I * x * t)

/-- This form of the divided-difference law also tests the zero gap. -/
structure HeatFilter (β : ℝ) (f : ℝ → ℂ) : Prop where
  int : Integrable f
  real : ∀ t, star (f t) = f t
  law : ∀ x : ℝ, response f x * (1 + Complex.exp ((β:ℂ)/2*x)) =
    (-(β:ℂ)/2) * ∫ s in (0:ℝ)..1, Complex.exp (s*((β:ℂ)/2*x))

variable {f : ℝ → ℂ} {β : ℝ}

theorem avg_int (hf : Integrable f) (hh : H.IsHermitian) (A : SpinMatrix n d) :
    Integrable (fun t => f t • heisenberg H A t) := by
  have hc : Continuous (fun t => heisenberg H A t) :=
    continuous_iff_continuousAt.mpr (fun t => (flow_deriv H A t).continuousAt)
  refine (integrable_norm_iff (f:=fun t => f t • heisenberg H A t)
    (hf.aestronglyMeasurable.smul hc.aestronglyMeasurable)).mp ?_
  simp_rw [norm_smul,spin_norm hh]
  exact hf.norm.mul_const _

theorem avg_herm (hf : HeatFilter β f) (hh : H.IsHermitian) (ha : A.IsHermitian) :
    star (average f H A) = average f H A := by
  let L : SpinMatrix n d →L[ℝ] SpinMatrix n d :=
    LinearMap.toContinuousLinearMap
      { toFun := star
        map_add' := star_add
        map_smul' := by intro r X; simp [star_smul] }
  change L (average f H A) = _
  rw [average,← L.integral_comp_comm (avg_int hf.int hh A)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by
    change star (f t • heisenberg H A t) = f t • heisenberg H A t
    rw [star_smul,hf.real,rot_rotate hh,star_eq_conjTranspose,conjTranspose_mul,
        conjTranspose_mul,conjTranspose_conjTranspose,ha.eq,mul_assoc])

theorem avg_basis (hf : Integrable f) (hh : H.IsHermitian) (A : SpinMatrix n d)
    (i j : Config n d) :
    basisMap hh (average f H A) i j =
      response f (hh.eigenvalues i - hh.eigenvalues j) * basisMap hh A i j := by
  let L := LinearMap.toContinuousLinearMap
    ((Matrix.entryLinearMap ℂ ℂ i j).comp (basisMap hh).toLinearEquiv.toLinearMap)
  change L (average f H A) = _
  rw [average,← L.integral_comp_comm (avg_int hf hh A),response,← integral_mul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by
    dsimp only
    rw [map_smul,smul_eq_mul]
    change f t * basisMap hh (heisenberg H A t) i j = _
    simpa only [one_mul,mul_assoc] using
      congrArg (f t * ·) (flow_basis hh A 1 t i j))

theorem avg_cont (hf : Integrable f) (hh : H.IsHermitian) (ha : A.IsHermitian) :
    Continuous (fun u : ℝ => average f (H + u • A) A) := by
  have ec : Continuous (exp : SpinMatrix n d → SpinMatrix n d) :=
    continuous_iff_continuousAt.mpr fun x => (exp_analytic (𝕂:=ℝ) x).continuousAt
  have herm (u : ℝ) : (H+u • A).IsHermitian :=
    hh.add (ha.smul (show IsSelfAdjoint u from star_trivial _))
  refine continuous_of_dominated
    (F:=fun u t => f t • heisenberg (H+u • A) A t)
    (fun u => (avg_int hf (herm u) A).aestronglyMeasurable) ?_
    (hf.norm.mul_const ‖A‖) ?_
  · intro u
    exact Filter.Eventually.of_forall (fun t => by rw [norm_smul,spin_norm (herm u)])
  · refine Filter.Eventually.of_forall fun t => ?_
    have hc : Continuous (fun u : ℝ => (Complex.I * (t : ℂ)) • (H+u • A)) := by fun_prop
    exact (continuous_const (y:=f t)).smul (((ec.comp hc).mul (continuous_const (y:=A))).mul
      (ec.comp hc.neg))

end SpinCut
end
