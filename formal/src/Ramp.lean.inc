open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

theorem drift_absorb17 (v D h : ℝ) (hD : 0 ≤ D) (hv : 0 ≤ v)
    (hh : h ≤ v/4) : h*D - v*D ≤ -(v/2)*D := by
  nlinarith [mul_le_mul_of_nonneg_right hh hD, mul_nonneg hv hD]

theorem entropy_channel17 (b x A D d v lam : ℝ)
    (hlam : 0 < lam) (hx : x^2 = 1+d)
    (hb : b^2 ≤ lam*(2*A+v*D)) :
    b*x - lam*d/2 - v*D ≤ lam/2 + A - v*D/2 := by
  apply le_of_mul_le_mul_left _ hlam
  nlinarith [sq_nonneg (lam*x-b), congrArg (fun y : ℝ => lam^2*y) hx]

theorem raw_channel17 (a b x v D : ℝ) (hv : 0 < v)
    (hx : x^2 = D) (hb : b^2 ≤ 2*v*a) :
    b*x - v*D ≤ a - v*D/2 := by
  apply le_of_mul_le_mul_left _ hv
  nlinarith [sq_nonneg (v*x-b), congrArg (fun y : ℝ => v^2*y) hx]

theorem residual_integral17 {f g h J E D : ℝ} (h0 : f ≤ g+h+J)
    (h1 : g ≤ D) (h2 : h ≤ E-D) : f ≤ E+J := by linarith

theorem edge_scale17 {p k z : ℝ} (ha : 0 < 1-z)
    (hk : 2*p/(1-z) < k) : 2*p+k*(z-1) < 0 := by
  have := (div_lt_iff₀ ha).mp hk
  nlinarith

theorem entropy_cutoff17 {u : ℝ} (hu : 0 < u) :
    1/(1+2*u) < 1/(1+u) := by
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

theorem entropy_remainder17 {u : ℝ} (hu : 0 < u) :
    2 - 2*(1+u)/(1+2*u) < 2*u := by
  rw [sub_lt_comm, lt_div_iff₀ (by positivity : 0 < 1+2*u)]
  nlinarith [mul_pos hu hu]

theorem raw_cutoff17 {u : ℝ} (hu : 0 < u) :
    (1-2*u)/(2*u) < 1/(1+2*u) ↔ 1 < 2*u+4*u^2 := by
  rw [div_lt_div_iff₀ (by positivity : 0 < 2*u) (by positivity : 0 < 1+2*u)]
  constructor <;> intro h <;> nlinarith

theorem raw_balance17 {u : ℝ} (hu : 0 < u) :
    1-2*u*((1-2*u)/(2*u)) = 2*u := by
  field_simp
  ring

theorem critical_example17 :
    let u : ℝ := 1/2
    2*(1+u) = 3 ∧ (1-2*u)/(2*u) = 0 := by norm_num

theorem sample_cutoff17 :
    let u : ℝ := 1/4
    1/(1+u) = 4/5 ∧ 1/(1+2*u) = 2/3 ∧
      2-2*(1+u)/(1+2*u) = 1/3 := by norm_num

theorem spacing_exists17 {p γ : ℝ} (hp : 0 < p) (hγ : 1/p < γ) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ 1+z < 2*p*(γ*z) := by
  have h : 1 < 2*p*γ-1 := by nlinarith [(div_lt_iff₀ hp).mp hγ]
  have h0 : 0 < 2*p*γ-1 := by linarith
  have hi : 1/(2*p*γ-1) < 1 := (div_lt_iff₀ h0).mpr (by linarith)
  obtain ⟨z, hz, hz'⟩ := exists_between hi
  exact ⟨z, lt_trans (by positivity) hz, hz', by nlinarith [(div_lt_iff₀ h0).mp hz]⟩

theorem weak_square17 {p γ z : ℝ} (hp : 0 < p) (ht : p ≤ 3/2)
    (hγ : γ ≤ 1) (hz : 0 < z) (h : 1+z < 2*p*(γ*z)) :
    1 < 2*z := by
  have h1 := mul_le_mul_of_nonneg_right hγ hz.le
  have h2 := mul_le_mul_of_nonneg_left h1 hp.le
  nlinarith [mul_le_mul_of_nonneg_right ht hz.le]

end SpinCut
end
