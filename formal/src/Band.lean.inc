open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
/-- The multiplier of twice the half-window average minus the full average. -/
theorem average_kernel_lower (t : ℝ) (ht : 10 ≤ t) :
    1 / 2 ≤ 1 - 2 * (Real.sin (t/2) / (t/2)) + Real.sin t / t := by
  have hp : 0 < t := by linarith
  field_simp
  linarith [Real.sin_le_one (t/2), Real.neg_one_le_sin t]

theorem average_kernel_upper (t : ℝ) (ht : 10 ≤ t) :
    1 - 2 * (Real.sin (t/2) / (t/2)) + Real.sin t / t ≤ 3 / 2 := by
  have hp : 0 < t := by linarith
  field_simp
  linarith [Real.neg_one_le_sin (t/2), Real.sin_le_one t]

theorem quiet_area (A e D half full line : ℝ)
    (h : A/2-e ≤ 2*half-full)
    (hs : |half-line/4| ≤ D) (hl : |full-line/2| ≤ D) :
    A ≤ 6*D + 2*e := by
  linarith [(abs_le.mp hs).2,(abs_le.mp hl).1]

theorem quiet_unpin (W x : ℕ → ℝ) {k : ℕ} (hx : gridOrdered x k)
    (b A e D half full : ℝ) (hz : W k = b*x k)
    (hw : |W k| ≤ e+2*A)
    (h : A/2-e ≤ 2*half-full)
    (hs : |half-W k/4| ≤ D) (hl : |full-W k/2| ≤ D)
    (hd : D ≤ nodeTV (fun i => W i - b*x i) k) :
    nodeTV W k ≤ 13*nodeTV (fun i => W i - b*x i) k + 5*e := by
  linarith only [nodal_unpin W x hx b hz,quiet_area A e D half full (W k) h hs hl,hw,hd]

theorem transfer_sq (a b e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (h : a ≤ b+e) :
    a^2 ≤ b^2 + 2*e := by
  rcases le_total a b with hle | hle
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 2-a-b by linarith)]

theorem shift_front (f g : ℕ → ℝ) {m d : ℕ} (hd : d ≤ m) (e : ℝ)
    (he : 0 ≤ e) (hf : ∀ i < m, f i ≤ 1) (hg : ∀ i < m, 0 ≤ g i)
    (step : ∀ i < m-d, f (d+i) ≤ g i+e) :
    (∑ i ∈ Finset.range m, f i) ≤ (∑ i ∈ Finset.range m, g i) + d + m*e := by
  have pref : ∑ i ∈ Finset.range d, f i ≤ (d:ℝ) := by
    simpa using Finset.sum_le_sum (s:=Finset.range d) (f:=f) (g:=fun _ => (1:ℝ))
      (fun i hi => hf i ((Finset.mem_range.mp hi).trans_le hd))
  have suf : ∑ i ∈ Finset.range (m-d), f (d+i) ≤
       (∑ i ∈ Finset.range (m-d), g i) + (↑(m-d):ℝ)*e := by
    have h := Finset.sum_le_sum (s:=Finset.range (m-d)) (f:=fun i => f (d+i))
      (g:=fun i => g i + e) (fun i hi => step i (Finset.mem_range.mp hi))
    simpa [Finset.sum_add_distrib] using h
  have gz : ∑ i ∈ Finset.range (m-d), g i ≤ ∑ i ∈ Finset.range m, g i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
    exact fun i hi _ => hg i (Finset.mem_range.mp hi)
  have hz := Finset.sum_range_add f d (m-d)
  rw [Nat.add_sub_of_le hd] at hz
  have hm : (↑(m-d):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m d
  linarith only [hz,suf,gz,pref,mul_le_mul_of_nonneg_right hm he]

theorem shell_budget {q : ℝ} (hq : q < 1) (hq0 : 0 ≤ q)
    (a b : ℝ) (ha : 0 ≤ a) {n : ℕ} (w : ℕ → ℝ)
    (hw : ∀ j < n, w j ≤ a*q^j + b*(1/2)^j) (hb : 0 ≤ b) :
    ∑ j ∈ Finset.range n, w j ≤ a/(1-q) + 2*b := by
  apply (Finset.sum_le_sum (s:=Finset.range n)
    (fun j hj => hw j (Finset.mem_range.mp hj))).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hsum (r : ℝ) (h : 0 ≤ r) (u : r < 1) :
      ∑ j ∈ Finset.range n, r^j ≤ 1/(1-r) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-r)]
    have v := geom_sum_mul r n
    linarith [pow_nonneg h n]
  have h1 := mul_le_mul_of_nonneg_left (hsum q hq0 hq) ha
  have h2 := mul_le_mul_of_nonneg_left (hsum (1/2) (by norm_num) (by norm_num)) hb
  norm_num at h2
  rw [div_eq_mul_one_div a]
  linarith only [h1,h2]

end SpinCut
end
