open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

theorem cone_cell18 (T n : ℝ) (hn : 0 < n) :
    (T/n^14)*n^3*n^2 = T/n^9 := by
  field_simp

theorem support_gap18 {T n C : ℝ} (ht : 0 ≤ T) (hn : 0 < n) (hc : 8*C ≤ n) :
    C*(T/n^9) ≤ (T/n^8)/8 := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hc ht]

theorem scale_constant18 : (2:ℝ) * 10 + 2 < 10^2 / 2 := by norm_num

theorem edge_extension18 {a b w : ℝ} (h : |a-b| ≤ 2*w)
    (y : ℝ) (hb : |b| ≤ y) : |a| ≤ y+2*w := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨h3,h4⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem vacuum_join18 {a b D E : ℝ} (ha : |a| ≤ D) (hb : |b| ≤ E) :
    |a+b| ≤ D+E := (abs_add_le _ _).trans (add_le_add ha hb)

theorem grid_trim18 {x y H : ℝ}
    (h : H < |x|) (hxy : |x-y| ≤ H/2) : H/2 < |y| := by
  linarith [abs_sub_abs_le_abs_sub x y]

theorem square_union18 {s p a e : ℝ} (he : 0 ≤ e)
    (h : s^2 ≤ p + e^2) (hp : p ≤ a^2) (ha : 0 ≤ a) : s ≤ a+e := by
  nlinarith [mul_nonneg ha he]

theorem truncation_tail18 {a b n x : ℝ} (hn : 0 < n)
    (h : x * n ≤ a*b) : x ≤ a*b/n :=
  (le_div_iff₀ hn).mpr h

theorem positive_schedule18 (f : ℕ → ℝ) (A B : ℝ)
    (h0 : f 0 ≤ A) (h : ∀ n, f (n+1) ≤ f n + B) (n : ℕ) :
    f n ≤ A + n*B := by
  induction n with
  | zero => simpa using h0
  | succ n ih => push_cast; linarith [h n]

theorem conjugate_errors18 (f : ℕ → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (h0 : f 0 ≤ 0) (h : ∀ n, f (n+1) ≤ a*f n + b)
    (n : ℕ) : f n ≤ b * ∑ i ∈ Finset.range n, a^i := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have ht := (h n).trans (add_le_add_left (mul_le_mul_of_nonneg_left ih ha) b)
    rw [Finset.sum_range_succ']
    rw [show (∑ i ∈ Finset.range n, a^(i+1)) = a * ∑ i ∈ Finset.range n, a^i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => pow_succ' a i)]
    exact ht.trans_eq (by ring)

theorem survivor_obstruction18 {x K L : ℝ} (hK : 0 < K)
    (h : K < x) (hL : x ≤ L) : 0 < L := hK.trans (h.trans_le hL)

theorem positive_mass18 {x y k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x + y ≤ k) : x ≤ k ∧ y ≤ k := by constructor <;> linarith

end SpinCut
end
