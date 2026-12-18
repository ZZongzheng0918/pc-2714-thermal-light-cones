open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
def gridVariation (S x : ℕ → ℝ) (N : ℕ) (c : ℝ) :=
  ∑ i ∈ Finset.range N, |S i-c| * |x (i+1)-x i|

theorem freq_pinned_parts (a h : ℕ → ℝ) {N : ℕ} (h0 : h 0 = 0)
    (hn : h N = 0) (c : ℝ) :
    ∑ i ∈ Finset.range N, a i*h (i+1) =
      ∑ i ∈ Finset.range N, (freqTail a N i-c)*(h (i+1)-h i) := by
  have hs := freq_parts a h N
  simp only [h0,sub_zero] at hs
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub, hn, h0]
  simpa using hs

theorem freq_weighted_step (x w g : ℕ → ℝ) {R L : ℝ} {i : ℕ}
    (hr : 0 < R) (hl : 0 ≤ L) (hw : |w (i+1)| ≤ 1)
    (hd : |w (i+1)-w i| ≤ L/R*|x (i+1)-x i|)
    (hg : |g (i+1)-g i| ≤ |x (i+1)-x i|) (hb : |g i-g 0| ≤ R) :
    |w (i+1)*(g (i+1)-g 0)-w i*(g i-g 0)| ≤
      (1+L)*|x (i+1)-x i| := by
  rw [show w (i+1)*(g (i+1)-g 0)-w i*(g i-g 0) =
    w (i+1)*(g (i+1)-g i)+(w (i+1)-w i)*(g i-g 0) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul hw hg (abs_nonneg _) zero_le_one)
    (mul_le_mul hd hb (abs_nonneg _) (by positivity))).trans
  apply le_of_eq
  field_simp

theorem freq_detrend (a x w : ℕ → ℝ) {N : ℕ} (hx : gridOrdered x N)
    {R L : ℝ} (hr : 0 < R) (hl : 0 ≤ L)
    (hR : ∀ i < N, x i ≤ R) (hn : w N = 0)
    (hw : ∀ i < N, |w (i+1)| ≤ 1)
    (hd : ∀ i < N, |w (i+1)-w i| ≤ L/R*|x (i+1)-x i|) (c : ℝ) :
    freqCost (fun i => a i*w (i+1)) x N ≤
      (1+L)*gridVariation (freqTail a N) x N c := by
  obtain ⟨g,hg,eq⟩ := freq_dual_witness (fun i => a i*w (i+1)) x N
  have hb (i : ℕ) (hi : i ≤ N) : |g i-g 0| ≤ x i := by
    induction i with
    | zero => simp [hx.1]
    | succ i ih =>
      have h : i < N := by omega
      have z := hg i h
      rw [abs_of_nonneg (sub_nonneg.mpr (hx.2 i h).2)] at z
      rw [show g (i+1)-g 0 = (g (i+1)-g i)+(g i-g 0) by ring]
      exact (abs_add_le _ _).trans (by linarith only [z,ih (by omega)])
  let f := fun i => w i*(g i-g 0)
  have he : freqCost (fun i => a i*w (i+1)) x N =
      ∑ i ∈ Finset.range N, a i*f (i+1) := by
    rw [← eq]
    simp only [mul_assoc,f]
  rw [he, freq_pinned_parts a f (by simp [f]) (by simp [f,hn]) c]
  unfold gridVariation
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  apply (le_abs_self _).trans
  rw [abs_mul,mul_left_comm (1+L)]
  exact mul_le_mul_of_nonneg_left (freq_weighted_step x w g hr hl (hw i hi') (hd i hi')
    (hg i hi') ((hb i hi'.le).trans (hR i hi'))) (abs_nonneg _)

theorem freq_flat_prefix (a w : ℕ → ℝ) {N k : ℕ} (hk : k ≤ N)
    (hw : ∀ i < k, w (i+1) = 1) (i : ℕ) (hi : i ≤ k) :
    freqTail (fun j => a j*w (j+1)) N i - freqTail a N i =
    freqTail (fun j => a j*w (j+1)) N k - freqTail a N k := by
  induction hi using Nat.decreasingInduction with
  | self => rfl
  | of_succ j hj ih =>
    rw [freqTail_step _ (hj.trans_le hk), freqTail_step a (hj.trans_le hk), hw j hj]
    linarith

end SpinCut
end
