open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem remainder_norm12 (y x z : F) (h : ℝ) :
    |‖y - x - h • z‖ - |h| * ‖z‖| ≤ ‖y‖ + ‖x‖ := by
  rw [← Real.norm_eq_abs h, ← norm_smul]
  have hh := abs_norm_sub_norm_le (y-x-h • z) (-(h • z))
  rw [norm_neg, sub_neg_eq_add, sub_add_cancel] at hh
  exact hh.trans (norm_sub_le _ _)

theorem signed_split12 (x y f g f' g' : F) (h : ℝ) :
    (y - x - h • (f' + g')) - (f - x - h • f') - (g - x - h • g') =
      y - f - g + x := by
  rw [smul_add]
  abel

omit [NormedSpace ℝ F] in
theorem mixed_norm12 (x y f g : F) :
    |‖y - f - g + x‖ - ‖y‖| ≤ ‖f‖ + ‖g‖ + ‖x‖ := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [show y - f - g + x - y = -(f+g)+x by abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  exact add_le_add_left (norm_add_le f g) _

end

theorem score_lower12 {ι : Type*} (s : Finset ι) (w x f : ι → ℝ) (m : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∑ i ∈ s, w i * x i = 0)
    (c : ℝ) (hc : c ≤ ∑ i ∈ s, w i * f i * x i) (hc0 : 0 ≤ c) :
    c ^ 2 ≤ (∑ i ∈ s, w i * (f i - m)^2) * ∑ i ∈ s, w i * (x i)^2 := by
  have he : (∑ i ∈ s, w i * f i * x i) =
      ∑ i ∈ s, w i * (f i-m) * x i := by
    conv_lhs => rw [← sub_zero (∑ i ∈ s, w i * f i * x i), ← mul_zero m, ← hm]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [he] at hc
  refine (pow_le_pow_left₀ hc0 hc 2).trans ?_
  let a := fun i => Real.sqrt (w i) * (f i-m)
  let b := fun i => Real.sqrt (w i) * x i
  have h := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have e1 : (∑ i ∈ s, a i * b i) = ∑ i ∈ s, w i * (f i-m) * x i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp [a,b]
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw i hi), mul_assoc]
  have e2 : (∑ i ∈ s, a i ^ 2) = ∑ i ∈ s, w i * (f i-m)^2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have e3 : (∑ i ∈ s, b i ^ 2) = ∑ i ∈ s, w i * (x i)^2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rwa [e1,e2,e3] at h

end SpinCut
end
