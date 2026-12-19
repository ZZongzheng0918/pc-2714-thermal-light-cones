open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/- Slab witnesses, compression and rare input states. -/
theorem tilted_witness19 {g w r a : ℝ} (hr : 0 ≤ r) (hg : g ≤ w*r)
    (hw : w ≤ a) : g ≤ a*r := hg.trans (mul_le_mul_of_nonneg_right hw hr)

theorem many_witnesses19 {ι : Type*} (s : Finset ι) (f : ι → ℝ) {b : ℝ}
    (h : ∀ i ∈ s, f i ≤ b) : ∑ i ∈ s, f i ≤ (s.card : ℝ) * b := by
  simpa using (Finset.sum_le_sum h : ∑ i ∈ s, f i ≤ ∑ _i ∈ s, b)

theorem witness_markov19 {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (b : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ha : ∀ i ∈ s, b ≤ a i) :
    b * ∑ i ∈ s, p i ≤ ∑ i ∈ s, a i * p i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (ha i hi) (hp i hi)

theorem compress_cost19 {x y z a b : ℝ} (hz : 0 ≤ z) (ha : x ≤ a) (hb : y ≤ b)
    (ht : z ≤ x+y) : z^2 ≤ (a+b)^2 := by
  exact pow_le_pow_left₀ hz (ht.trans (add_le_add ha hb)) 2

theorem compressed_mode19 {p q l t : ℝ} (hl : 0 < l) (h : l*p ≤ t)
    (hq : p + q = 1) : 1-t/l ≤ q := by
  have h1 : p ≤ t/l := (le_div_iff₀ hl).mpr (by linarith)
  linarith

theorem slab_width19 {v s m k : ℝ} (hs : 0 < s) (hm : 0 < m) (hk : 0 < k)
    (hv : v = k*s^2/m/s) : s/v = m/k := by
  rw [hv]
  field_simp

theorem product_rare19 {q : ℝ} (h : 0 ≤ q) (k : ℕ) :
    (q^k)^2 = (q^2)^k ∧ 0 ≤ q^k := by
  constructor
  · rw [← pow_mul, ← pow_mul, mul_comm k]
  · positivity

theorem net_budget19 {a d m n : ℝ} (hn : 0 < n) (h : 0 ≤ m)
    (hd : a*d ≤ 1/4) : a*n*(d*m/n) ≤ m/4 := by
  rw [show a*n*(d*m/n) = a*d*m by field_simp]
  nlinarith [mul_le_mul_of_nonneg_right hd h]

theorem expected_loss19 {x y w : ℝ} (h : x ≤ y + w) :
    x ≤ 2*max y w := by linarith [le_max_left y w, le_max_right y w]

theorem trace_clipping19 {r p a b : ℝ} (hr : 0 ≤ r) (h : r ≤ a*p)
    (h1 : a ≤ b) (hp : 0 ≤ p) : 0 ≤ b*p ∧ r ≤ b*p := by
  have ht := h.trans (mul_le_mul_of_nonneg_right h1 hp)
  exact ⟨hr.trans ht, ht⟩

theorem shadow_failure19 {x M b : ℝ} (h : b < x) (ht : x ≤ M) :
    b < M := h.trans_le ht

end SpinCut
end
