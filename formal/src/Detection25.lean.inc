open scoped BigOperators
noncomputable section
namespace Detection25

theorem drift_window {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (l L : ℝ) (hl : 0 ≤ l) (hL : 0 < L)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s, p i = 1)
    (hm : 4*l ≤ ∑ i ∈ s, p i * x i)
    (hv : ∑ i ∈ s, p i * (x i)^2 ≤ l*L) :
    2*l ≤ L * ∑ i ∈ s, if l ≤ x i ∧ x i ≤ L then p i else 0 := by
  have hi : (∑ i ∈ s, p i * x i) ≤
      ∑ i ∈ s, (p i*l + L*(if l ≤ x i ∧ x i ≤ L then p i else 0) +
        p i*(x i)^2/L) := by
    refine Finset.sum_le_sum ?_
    intro i h
    have hpi := hp i h
    have hx : 0 ≤ p i*(x i)^2/L := by positivity
    split
    · next hg =>
        nlinarith [mul_le_mul_of_nonneg_left hg.2 hpi, mul_nonneg hpi hl]
    · next hn =>
        by_cases hs : l ≤ x i
        · have hlt : L < x i := lt_of_not_ge fun a => hn ⟨hs, a⟩
          have he : p i * x i ≤ p i * (x i)^2 / L := by
            rw [le_div_iff₀ hL, mul_assoc]
            exact mul_le_mul_of_nonneg_left (by nlinarith) hpi
          linarith [mul_nonneg hpi hl]
        · linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hs) hpi]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_div, ht, one_mul] at hi
  linarith [(div_le_iff₀ hL).mpr hv]

theorem hit_count {ι κ : Type*} (A B : Finset ι) (T : Finset κ)
    (W : κ → ι → ι → ℝ) (q : ℝ)
    (h : ∀ i ∈ A, q ≤ ∑ t ∈ T, ∑ j ∈ B, W t i j)
    (hc : ∀ t ∈ T, ∀ j ∈ B, ∑ i ∈ A, W t i j ≤ 1) :
    A.card * q ≤ (T.card : ℝ) * B.card := by
  calc
    _ = ∑ _i ∈ A, q := by simp
    _ ≤ ∑ i ∈ A, ∑ t ∈ T, ∑ j ∈ B, W t i j := Finset.sum_le_sum h
    _ = ∑ t ∈ T, ∑ j ∈ B, ∑ i ∈ A, W t i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ _t ∈ T, ∑ _j ∈ B, (1 : ℝ) :=
      Finset.sum_le_sum fun t ht => Finset.sum_le_sum (hc t ht)
    _ = _ := by simp

theorem likelihood_mass {ι : Type*} (s : Finset ι) (p f : ι → ℝ)
    (a w : ℝ) (hw : 0 < w)
    (h : ∀ i ∈ s, w * (a * f i) ≤ p i) (ht : ∑ i ∈ s, p i ≤ w) :
    a * ∑ i ∈ s, f i ≤ 1 := by
  apply le_of_mul_le_mul_left _ hw
  rw [mul_one, Finset.mul_sum, Finset.mul_sum]
  exact (Finset.sum_le_sum h).trans ht

theorem measurement_tail {t h b c : ℝ} (ht : t ≤ c + b)
    (hc : c^2 ≤ h*t) (hp : 0 ≤ h) (hn : 0 ≤ t) :
    t ≤ h + 2*b := by
  have he : (2*c)^2 ≤ (h+t)^2 := by nlinarith [sq_nonneg (h-t)]
  nlinarith

theorem binary_round {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    |x - (if 1/2 ≤ x then 1 else 0)| ≤ 2 * (x - x^2) := by
  split
  · rw [abs_of_nonpos (by linarith)]
    nlinarith
  · rw [sub_zero, abs_of_nonneg hx]
    nlinarith

theorem gain_from_strip {a b c J K : ℝ}
    (h₁ : a-b ≤ 3*J) (h₂ : 6*J ≤ c-b) (h₃ : K ≤ J/4) :
    12*K ≤ c-a := by linarith

theorem shift_budget {a b c d e L : ℝ}
    (h : 11*L ≤ a) (hb : b ≤ 2*L)
    (hc : c ≤ L) (hd : d ≤ L) (he : a-b-c-d ≤ e) :
    7*L ≤ e := by linarith

theorem amplitude_transfer {x y z e : ℝ}
    (h : y^2 + e ≤ x^2) (he : 0 ≤ e)
    (hn : 0 ≤ x) (hx : x ≤ 1) (ha : x ≤ z + y) :
    e^2/4 ≤ z^2 := by
  have h₁ : y ≤ x := by nlinarith
  have h₂ : y ≤ 1 := h₁.trans hx
  have h₃ : e ≤ 2*(x-y) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 2-(x+y) by linarith)]
  nlinarith

end Detection25
end
