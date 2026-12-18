open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

section
variable {F : Type*} [NormedAddCommGroup F]

theorem pair_sum13 (a b c d : F) :
    (a+d) + (c+b) = (a+b) + (c+d) := by abel

theorem pair_energy13 (a b c d : F)
    (h : ∀ u ∈ ({a,c} : Set F), ∀ v ∈ ({b,d} : Set F),
      ‖u+v‖^2 = ‖u‖^2 + ‖v‖^2) :
    ‖a+d‖^2 + ‖c+b‖^2 = ‖a+b‖^2 + ‖c+d‖^2 := by
  rw [h a (by simp) d (by simp), h c (by simp) b (by simp),
    h a (by simp) b (by simp), h c (by simp) d (by simp)]
  ring

theorem exit_balance13 (M : ℕ) (s p : ℕ → ℝ) (h0 : s 0 = 1)
    (hl : ∀ n < M, s (n+1) + p n = s n) :
    s M + ∑ n ∈ Finset.range M, p n = 1 := by
  induction M with
  | zero => simpa using h0
  | succ M ih =>
    rw [Finset.sum_range_succ]
    linarith [hl M (by omega), ih (fun n hn => hl n (by omega))]

theorem exit_count13 {ι : Type*} (s : Finset ι) (f : ι → F) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2).trans ?_
  simpa using h

theorem exit_bound13 (x y p a e : ℝ) (hy : y ^ 2 ≤ a * p)
    (h : |x - y| ≤ e) : x ^ 2 ≤ 2 * a * p + 2 * e ^ 2 := by
  have he := pow_le_pow_left₀ (abs_nonneg (x-y)) h 2
  rw [sq_abs] at he
  nlinarith [sq_nonneg (x-2*y)]

theorem relay_error13 (m : ℕ) (e : ℝ) (a : ℕ → F)
    (h : ∀ j < m, ‖a (j+1)-a j‖ ≤ e) : ‖a m-a 0‖ ≤ (m:ℝ)*e := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := h m (by omega)
    have h2 := ih (fun i hi => h i (by omega))
    rw [show a (m+1) - a 0 = (a (m+1) - a m) + (a m - a 0) by abel]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith

end

end SpinCut
end
