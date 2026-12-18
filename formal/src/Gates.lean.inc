open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

section
variable {F : Type*} [NormedAddCommGroup F]

def rect13 (Y : ℕ → ℕ → F) (i j : ℕ) : F :=
  Y i j - Y (i+1) j - (Y i (j+1) - Y (i+1) (j+1))

theorem rect_sum13 (Y : ℕ → ℕ → F) (m n : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, rect13 Y i j) =
      Y 0 0 - Y m 0 - (Y 0 n - Y m n) := by
  have row (i : ℕ) : (∑ j ∈ Finset.range n, rect13 Y i j) =
      Y i 0 - Y (i+1) 0 - (Y i n - Y (i+1) n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold rect13
      abel
  simp_rw [row]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    abel

theorem rect_eq_zero13 (Y : ℕ → ℕ → F) (i j : ℕ)
    (ha : Y i j = Y i (j+1)) (hb : Y (i+1) j = Y (i+1) (j+1)) :
    rect13 Y i j = 0 := by
  unfold rect13
  rw [ha,hb,sub_self]

theorem rect_small13 (Y : ℕ → ℕ → F) (i j : ℕ) (e : ℝ)
    (ha : ‖Y i j - Y i (j+1)‖ ≤ e)
    (hb : ‖Y (i+1) j - Y (i+1) (j+1)‖ ≤ e) :
    ‖rect13 Y i j‖ ≤ 2 * e := by
  have h : rect13 Y i j =
      (Y i j - Y i (j+1)) - (Y (i+1) j - Y (i+1) (j+1)) := by
    unfold rect13
    abel
  rw [h, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

theorem fixed_ref13 (Y : F) (a b c : F) (e : ℝ)
    (ha : ‖a‖ ≤ e) (hb : ‖b‖ ≤ e) (hc : ‖c‖ ≤ e) :
    ‖Y - (Y - a - b + c)‖ ≤ 3 * e := by
  rw [show Y - (Y - a - b + c) = a + b - c by abel]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_add_le a b]

theorem activation_pair13 (h u v : F) (e : ℝ)
    (hu : ‖u‖ ≤ e) (hv : ‖v‖ ≤ e) :
    ‖(h-u) - (h-v)‖ ≤ 2 * e := by
  rw [show h-u-(h-v) = v-u by abel,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hv hu)

theorem discarded_cells13 {ι : Type*} (s : Finset ι) (f : ι → F) (e : ℝ)
    (hb : ∀ i ∈ s, ‖f i‖ ≤ e) :
    ‖∑ i ∈ s, f i‖ ≤ s.card * e := by
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_sum hb)

end

end SpinCut
end
