open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

theorem switch_average12 {ι : Type*} [DecidableEq ι] (s : Finset ι) (p y : ι → ℝ)
    (bad : Finset ι) (a : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    (ha : 0 ≤ a) (hy : ∀ i ∈ s, y i ≤ 1)
    (hg : ∀ i ∈ s, i ∉ bad → y i ≤ a) :
    ∑ i ∈ s, p i * y i ≤ a + ∑ i ∈ s, (if i ∈ bad then p i else 0) := by
  classical
  have he : a = ∑ i ∈ s, p i * a := by rw [← Finset.sum_mul, hp1, one_mul]
  calc
    _ ≤ ∑ i ∈ s, (p i * a + (if i ∈ bad then p i else 0)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      split_ifs with h
      · have hh := mul_le_mul_of_nonneg_left (hy i hi) (hp i hi)
        have hn := mul_nonneg (hp i hi) ha
        linarith
      · rw [add_zero]
        exact mul_le_mul_of_nonneg_left (hg i hi h) (hp i hi)
    _ = _ := by rw [Finset.sum_add_distrib, ← he]

theorem gap_sum12 {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (L : ℝ) (hx : ∀ i ∈ s, L ≤ x i) :
    (s.card:ℝ)*L ≤ ∑ i ∈ s, x i := by
  simpa using Finset.sum_le_sum hx

theorem rank_scale12 (d L : ℝ) (hl : 0 ≤ L) :
    L*(1+d)/3 ≤ L*max 1 (d-1) := by
  have ha : (1+d)/3 ≤ max 1 (d-1) := by
    rcases le_total d 2 with hh | hh
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ha hl

theorem conditional_lift12 {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (e : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (h1 : ∑ i ∈ s, p i = 1)
    (hx : ∀ i ∈ s, |x i| ≤ e) : ∑ i ∈ s, p i * (x i)^2 ≤ e^2 := by
  calc
    _ ≤ ∑ i ∈ s, p i * e^2 := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i hi)
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hx i hi) 2
    _ = _ := by rw [← Finset.sum_mul, h1, one_mul]

theorem resonance_minorant12 (x y : ℝ) (hy : |y| ≤ 1) :
    (1-x^2)*y^4 ≤ if |x| ≤ 1 then 1 else 0 := by
  split_ifs with h
  · have ht := pow_le_pow_left₀ (abs_nonneg y) hy 4
    have hb : y^4 ≤ 1 := by
      rw [show (4:ℕ) = 2*2 from rfl, pow_mul, sq_abs, ← pow_mul] at ht
      simpa using ht
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ y^4 by positivity)]
  · have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_of_not_ge h) 2
    have hb : 1 ≤ x^2 := by simpa using ht
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

end SpinCut
end
