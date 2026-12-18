open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

open scoped RealInnerProductSpace
variable {ι F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem flips_sq11 (s : Finset ι) (G : ι → F)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (G i) (G j) = 0) :
    ‖∑ i ∈ s, G i‖ ^ 2 = ∑ i ∈ s, ‖G i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi, real_inner_self_eq_norm_sq]
  exact fun j hj h => orth i hi j hj (Ne.symm h)

theorem flips_bound11 (s : Finset ι) (G : ι → F) (w : ι → ℝ)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (G i) (G j) = 0)
    (hb : ∀ i ∈ s, ‖G i‖ ≤ w i) :
    ‖∑ i ∈ s, G i‖ ^ 2 ≤ ∑ i ∈ s, w i ^ 2 := by
  rw [flips_sq11 s G orth]
  exact Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hb i hi) _

theorem flips_pair11 (s : Finset ι) (p : Finset (ι × ι))
    (hp : p ⊆ s ×ˢ s) (G : ι × ι → F) (w : ι → ℝ) (c : ℝ)
    (orth : ∀ i ∈ p, ∀ j ∈ p, i ≠ j → inner ℝ (G i) (G j) = 0)
    (hb : ∀ i ∈ p, ‖G i‖ ≤ c * w i.1 * w i.2) :
    ‖∑ i ∈ p, G i‖ ^ 2 ≤ c ^ 2 * (∑ i ∈ s, w i ^ 2) ^ 2 := by
  calc
    _ ≤ ∑ i ∈ p, (c * w i.1 * w i.2) ^ 2 :=
      flips_bound11 p G (fun i => c * w i.1 * w i.2) orth hb
    _ ≤ ∑ i ∈ s ×ˢ s, (c * w i.1 * w i.2) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      simp only [Finset.sum_product, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      ring

theorem spins_difference11 {m : ℕ} (X Y U V : Matrix (Fin m) (Fin m) ℂ)
    (h : U + V = 0) : X * U + Y * V = (X-Y) * U := by
  rw [show V = -U by rw [← neg_add_cancel_left U V, h, add_zero]]
  rw [sub_mul,mul_neg,sub_eq_add_neg]

end SpinCut
end
