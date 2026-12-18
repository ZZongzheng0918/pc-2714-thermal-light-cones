open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

open scoped ComplexConjugate
theorem dephase_sum11 {ι σ : Type*} (s : Finset ι) (p : Finset σ)
    (a : ι → ℂ) (w : σ → ℂ) (u : ι → σ → ℂ) :
    (∑ z ∈ p, w z * ((∑ i ∈ s, a i * u i z) * conj (∑ i ∈ s, a i * u i z))) =
      ∑ i ∈ s, ∑ j ∈ s, a i * conj (a j) *
        (∑ z ∈ p, w z * (u i z * conj (u j z))) := by
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

theorem oscillation_bound11 {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (g : ι → ι → ℂ) (M C : ℝ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ M) (hm : 0 ≤ M)
    (hg : ∀ i ∈ s, ∑ j ∈ s, ‖g i j‖ ≤ C) :
    ‖∑ i ∈ s, ∑ j ∈ s, a i * conj (a j) * g i j‖ ≤ s.card * (M^2 * C) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg i hi) (sq_nonneg M))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  simp only [norm_mul, RCLike.norm_conj, sq]
  gcongr
  · exact ha i hi
  · exact ha j hj

theorem shell_cost11 (q e : ℝ) (n k : ℕ) (h : 0 < q) (hq : q ≤ 1) (he : 0 ≤ e) :
    q ^ (n - 2*k) * e^k ≤ q^n * (e / q^2)^k := by
  rw [div_pow, ← pow_mul, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  rw [mul_right_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one h.le hq (by omega)) (by positivity)

end SpinCut
end
