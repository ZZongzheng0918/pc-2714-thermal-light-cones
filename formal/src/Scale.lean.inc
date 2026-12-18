open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

def scaleDen14 (p x : ℝ) := 2*((p-1)+(p+(p-1)^2)*x)
def scaleLimit14 (p : ℝ) := (3/2-p)/(p+(p-1)^2)
def scaleNext14 (p x : ℝ) := x / scaleDen14 p x

theorem scale_formula14 (p x : ℝ) (hp : 1 < p) :
    scaleDen14 p x = 1+2*(p+(p-1)^2)*(x-scaleLimit14 p) := by
  unfold scaleDen14 scaleLimit14
  have h : p+(p-1)^2 ≠ 0 := by nlinarith [sq_nonneg (p-1)]
  field_simp
  ring

theorem scale_den14 {p x : ℝ} (hp : 1 < p) (hx : scaleLimit14 p < x) :
    1 < scaleDen14 p x := by
  rw [scale_formula14 p x hp]
  have hp' : 0 < p+(p-1)^2 := by nlinarith [sq_nonneg (p-1)]
  have h := mul_pos hp' (sub_pos.mpr hx)
  linarith

theorem scale_balance14 {p x : ℝ} (hp : 1 < p) (hx : scaleLimit14 p < x) :
    p * (((1+(p-1)*x)/scaleDen14 p x) + scaleNext14 p x) = ((1+(p-1)*x)/scaleDen14 p x) + 1/2 := by
  have hd : scaleDen14 p x ≠ 0 := by linarith [scale_den14 hp hx]
  unfold scaleNext14
  field_simp
  unfold scaleDen14
  ring

theorem scale_diff14 {p x : ℝ} (hp : 1 < p) (hx : scaleLimit14 p < x) :
    scaleNext14 p x - scaleLimit14 p =
      2*(p-1)*(x-scaleLimit14 p) / scaleDen14 p x := by
  have hd : scaleDen14 p x ≠ 0 := by linarith [scale_den14 hp hx]
  have h : p+(p-1)^2 ≠ 0 := by nlinarith [sq_nonneg (p-1)]
  unfold scaleNext14 scaleLimit14
  field_simp
  unfold scaleDen14
  ring

theorem scale_shrink14 {p x : ℝ} (hp : 1 < p) (hx : scaleLimit14 p < x) :
    0 < scaleNext14 p x - scaleLimit14 p ∧
    scaleNext14 p x - scaleLimit14 p ≤ 2*(p-1)*(x-scaleLimit14 p) := by
  rw [scale_diff14 hp hx]
  have ha : 0 < 2*(p-1)*(x-scaleLimit14 p) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp)) (sub_pos.mpr hx)
  have hd := scale_den14 hp hx
  exact ⟨div_pos ha (by linarith), div_le_self ha.le hd.le⟩

theorem scale_rate14 (p : ℝ) (hp : 1 < p) (x : ℕ → ℝ) (hx : scaleLimit14 p < x 0)
    (hr : ∀ k, x (k+1) = scaleNext14 p (x k)) (k : ℕ) :
    scaleLimit14 p < x k ∧
    x k - scaleLimit14 p ≤ (2*(p-1))^k * (x 0 - scaleLimit14 p) := by
  induction k with
  | zero => exact ⟨hx, by simp⟩
  | succ k ih =>
    rw [hr, pow_succ', mul_assoc]
    obtain ⟨ha,hb⟩ := scale_shrink14 hp ih.1
    exact ⟨sub_pos.mp ha, hb.trans (mul_le_mul_of_nonneg_left ih.2 (by linarith))⟩

theorem example_scale14 :
    scaleLimit14 (5/4) = 4/21 ∧ scaleNext14 (5/4) (1/4) = 8/37 ∧
      scaleNext14 (5/4) (8/37) = 16/79 := by
  norm_num [scaleLimit14, scaleNext14, scaleDen14]

theorem pace14 {p x : ℝ} (hp : 1 < p) (hx : scaleLimit14 p < x) :
    (1+(p-1)*x) / scaleDen14 p x - (p-1)*scaleNext14 p x =
    1 / scaleDen14 p x := by
  have hd : scaleDen14 p x ≠ 0 := by linarith [scale_den14 hp hx]
  unfold scaleNext14
  field_simp
  ring

theorem inherit14 {p x : ℝ} (hp : 1 < p) (hx : scaleLimit14 p < x) :
    (1+(p-1)*x) / scaleDen14 p x < 1 + (p-1)*scaleNext14 p x := by
  have hi := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1) (scale_den14 hp hx)
  rw [div_one] at hi
  linarith [pace14 hp hx]

end SpinCut
end
