open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- A dimensionless real-time kernel. Shifting the frequency by 2h
    produces the second member of the modular pair. -/
def pulse (h t : ℝ) : ℂ :=
  Complex.exp ((-1:ℂ)*(t:ℂ)^2 + (-2*Complex.I*(h:ℂ))*(t:ℂ) + (h:ℂ)^2)

def mass : ℝ := Real.sqrt Real.pi

theorem mass_pos : 0 < mass := Real.sqrt_pos.mpr Real.pi_pos

theorem pulse_norm (h t : ℝ) :
    ‖pulse h t‖ = Real.exp (h^2) * Real.exp (-1*t^2) := by
  rw [pulse,Complex.norm_exp,← Real.exp_add]
  congr 1
  simp [Complex.mul_re,Complex.mul_im,pow_two]
  ring

theorem pulse_int (h : ℝ) : Integrable (pulse h) := by
  refine (integrable_norm_iff ?_).mp ?_
  · unfold pulse
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · simp_rw [pulse_norm]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).const_mul _

theorem pulse_zero (t : ℝ) : pulse 0 t = (Real.exp (-1*t^2) : ℂ) := by
  simp [pulse,Complex.ofReal_exp]

theorem mass_eq : (∫ t : ℝ, Real.exp (-1*t^2)) = mass := by
  simpa [mass] using integral_gaussian 1

theorem pulse_mass : (∫ t : ℝ, pulse 0 t) = (mass:ℂ) := by
  simp_rw [pulse_zero]
  rw [integral_complex_ofReal,mass_eq]

theorem pulse_fourier (h u : ℝ) :
    (∫ t : ℝ, pulse h t * Complex.exp (Complex.I * u * (t:ℂ))) =
    Complex.exp ((h:ℂ)*u) * ∫ t : ℝ, pulse 0 t * Complex.exp (Complex.I * u * (t:ℂ)) := by
  have hq (v : ℝ) : (∫ t : ℝ, pulse v t * Complex.exp (Complex.I * u * (t:ℂ))) =
      ((Real.pi:ℂ) / -(-1:ℂ)) ^ (1/2:ℂ) *
        Complex.exp ((v:ℂ)^2 - (-2*Complex.I*(v:ℂ) + Complex.I*u)^2 / (4 * (-1:ℂ))) := by
    have key (t : ℝ) : pulse v t * Complex.exp (Complex.I * u * (t:ℂ)) =
        Complex.exp ((-1:ℂ) * t ^ 2 + (-2*Complex.I*(v:ℂ) + Complex.I*u)*t + (v:ℂ)^2) := by
      rw [pulse, ← Complex.exp_add]
      congr 1
      ring
    simp_rw [key]
    exact integral_cexp_quadratic (by norm_num : (-1:ℂ).re < 0) _ _
  rw [hq,hq,mul_left_comm (Complex.exp _),← Complex.exp_add]
  congr 2
  push_cast
  linear_combination ((h:ℂ)^2 - (u:ℂ)*(h:ℂ)) * Complex.I_sq

def smear (H B : SpinMatrix n d) (σ h : ℝ) : SpinMatrix n d :=
  (mass:ℂ)⁻¹ • ∫ t : ℝ, pulse h t • heisenberg H B (σ*t)

theorem smear_int (hh : H.IsHermitian) (B : SpinMatrix n d) (σ h : ℝ) :
    Integrable (fun t : ℝ => pulse h t • heisenberg H B (σ*t)) := by
  have hc : Continuous (fun t : ℝ => heisenberg H B t) :=
    continuous_iff_continuousAt.mpr (fun t => (flow_deriv H B t).continuousAt)
  refine (integrable_norm_iff ?_).mp ?_
  · exact ((show Continuous (pulse h) by unfold pulse; fun_prop).smul
      (hc.comp (show Continuous (fun t : ℝ => σ*t) by fun_prop))).aestronglyMeasurable
  · simp_rw [norm_smul,spin_norm hh]
    exact (pulse_int h).norm.mul_const _

theorem smear_norm (hh : H.IsHermitian) (hb : ‖B‖ = 1) (σ h : ℝ) :
    ‖smear H B σ h‖ ≤ Real.exp (h^2) := by
  have hm := mass_pos
  rw [smear, norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity : 0 ≤ mass⁻¹)).trans
  simp_rw [norm_smul,spin_norm hh,hb,mul_one,pulse_norm]
  rw [integral_const_mul,mass_eq]
  exact le_of_eq (by field_simp)

def firstMoment : ℝ := mass⁻¹ * ∫ t : ℝ, ‖t * Real.exp (-1*t^2)‖

theorem moment_nonneg : 0 ≤ firstMoment :=
  mul_nonneg (inv_nonneg.mpr mass_pos.le) (integral_nonneg fun _ => norm_nonneg _)

theorem smear_close (hh : H.IsHermitian) (B : SpinMatrix n d) {σ : ℝ} (hs : 0 ≤ σ) :
    ‖B-smear H B σ 0‖ ≤ firstMoment * ‖H*B-B*H‖ * σ := by
  have mp := mass_pos
  have me : (mass:ℂ) ≠ 0 := by exact_mod_cast mp.ne'
  have hconst : (∫ t : ℝ, pulse 0 t • B) = (mass:ℂ) • B := by
    rw [integral_smul_const,pulse_mass]
  have ident : B-smear H B σ 0 =
      (mass:ℂ)⁻¹ • ∫ t : ℝ, pulse 0 t • (B-heisenberg H B (σ*t)) := by
    simp_rw [smul_sub]
    rw [integral_sub ((pulse_int 0).smul_const B) (smear_int hh _ _ _),hconst,smul_sub,inv_smul_smul₀ me]
    rfl
  rw [ident,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp]
  have im := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).norm
  have hi := im.mul_const (‖H*B-B*H‖*σ)
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi ?_)
    (inv_nonneg.mpr mp.le)).trans ?_
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [norm_smul,pulse_norm,norm_sub_rev B]
    apply (mul_le_mul_of_nonneg_left (norm_evolve_sub hh B _) (by positivity)).trans
    rw [abs_mul,abs_of_nonneg hs,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),
      zero_pow (by decide : 2 ≠ 0),Real.exp_zero]
    exact le_of_eq (by ring)
  · rw [integral_mul_const]
    unfold firstMoment
    exact le_of_eq (by ring)

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- Coordinates in the spectral basis of the finite Hamiltonian. -/
def basisMap (hh : H.IsHermitian) : SpinMatrix n d ≃ₐ[ℂ] SpinMatrix n d :=
  (Unitary.conjStarAlgAut ℂ _ (star hh.eigenvectorUnitary)).toAlgEquiv

theorem exp_basis (hh : H.IsHermitian) (z : ℂ) :
    basisMap hh (exp (z • H)) =
      diagonal (fun i => Complex.exp (z * hh.eigenvalues i)) := by
  let U := star hh.eigenvectorUnitary
  have hU : IsUnit (U : SpinMatrix n d) :=
    ⟨⟨U,star (U : SpinMatrix n d),Unitary.coe_mul_star_self U,Unitary.coe_star_mul_self U⟩,rfl⟩
  have transport (M : SpinMatrix n d) : basisMap hh (exp M) = exp (basisMap hh M) := by
    change (U : SpinMatrix n d) * exp M * star (U : SpinMatrix n d) =
      exp ((U : SpinMatrix n d) * M * star (U : SpinMatrix n d))
    rw [← Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self U),Matrix.exp_conj _ M hU]
  have h : basisMap hh H = diagonal (fun i => (hh.eigenvalues i : ℂ)) :=
    hh.conjStarAlgAut_star_eigenvectorUnitary
  rw [transport,map_smul,h,← diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,Complex.exp_eq_exp_ℂ]

theorem flow_basis (hh : H.IsHermitian) (B : SpinMatrix n d)
    (σ t : ℝ) (i j : Config n d) :
    basisMap hh (heisenberg H B (σ*t)) i j =
      Complex.exp (Complex.I * (↑(σ*(hh.eigenvalues i-hh.eigenvalues j)):ℂ) * t) *
      basisMap hh B i j := by
  unfold heisenberg
  dsimp only
  rw [← neg_smul,map_mul,map_mul,exp_basis hh,exp_basis hh,mul_diagonal,diagonal_mul,
    mul_right_comm,← Complex.exp_add]
  push_cast
  congr 2
  ring

theorem heat_basis (hh : H.IsHermitian) (β : ℝ) :
    basisMap hh (exp ((-(β:ℂ)/2) • H)) =
      diagonal (fun i => Complex.exp ((-(β:ℂ)/2) * hh.eigenvalues i)) :=
  exp_basis hh _

theorem heat_form (H : SpinMatrix n d) (β : ℝ) :
    ∃ c : ℂ, omega β H = c • exp ((-(β:ℂ)/2) • H) := by
  unfold omega gibbsQuarter
  dsimp only
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,← Matrix.exp_add_of_commute _ _ (Commute.refl _),
      ← add_smul,show -(β:ℂ)/4 + -(β:ℂ)/4 = -(β:ℂ)/2 by ring]
  exact ⟨_,rfl⟩

theorem smear_basis (hh : H.IsHermitian) (B : SpinMatrix n d)
    (σ h : ℝ) (i j : Config n d) :
    basisMap hh (smear H B σ h) i j =
      (mass:ℂ)⁻¹ * ((∫ t : ℝ, pulse h t *
        Complex.exp (Complex.I * (↑(σ*(hh.eigenvalues i-hh.eigenvalues j)):ℂ) * t)) *
          basisMap hh B i j) := by
  let L := LinearMap.toContinuousLinearMap
    ((Matrix.entryLinearMap ℂ ℂ i j).comp (basisMap hh).toLinearEquiv.toLinearMap)
  change L (smear H B σ h) = _
  rw [smear,map_smul,smul_eq_mul,← L.integral_comp_comm (smear_int hh _ _ _)]
  have step (t : ℝ) : L (pulse h t • heisenberg H B (σ*t)) =
      (pulse h t * Complex.exp (Complex.I * (↑(σ*(hh.eigenvalues i-hh.eigenvalues j)):ℂ) * t)) *
      basisMap hh B i j := by
    rw [map_smul,smul_eq_mul]
    change pulse h t * basisMap hh (heisenberg H B (σ*t)) i j = _
    rw [flow_basis,← mul_assoc (pulse h t)]
  simp_rw [step]
  rw [integral_mul_const]

theorem smear_pass (hh : H.IsHermitian) (B : SpinMatrix n d) (β σ h : ℝ)
    (shift : h * σ = β/2) :
    smear H B σ 0 * omega β H = omega β H * smear H B σ h := by
  obtain ⟨c,eq⟩ := heat_form H β
  rw [eq,mul_smul_comm,smul_mul_assoc]
  congr 1
  apply (basisMap hh).injective
  rw [map_mul,map_mul,heat_basis]
  ext i j : 1
  rw [mul_diagonal,diagonal_mul,smear_basis,smear_basis,pulse_fourier h]
  have mul : (h:ℂ)*σ = (β:ℂ)/2 := by exact_mod_cast shift
  have key : Complex.exp (-(β:ℂ)/2 * hh.eigenvalues i) *
      Complex.exp ((h:ℂ) * (↑(σ*(hh.eigenvalues i-hh.eigenvalues j)):ℂ)) =
      Complex.exp (-(β:ℂ)/2 * hh.eigenvalues j) := by
    rw [← Complex.exp_add]
    push_cast
    rw [← mul_assoc (h:ℂ),mul]
    congr 1
    ring
  rw [← key]
  ring

end SpinCut
end
