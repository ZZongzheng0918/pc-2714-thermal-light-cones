open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

theorem entropy_slope16 (g v e t : ℝ) (h : |v| ≤ g) :
    v - t*e ≤ g - t*e := by linarith [le_abs_self v]

theorem entropy_budget16 (a x k : ℝ) (hk : 0 < k) :
    a*x - k*(x^2-1) ≤ k + a^2/(4*k) := by
  have h := sq_nonneg (2*k*x-a)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4*k)]
  nlinarith

theorem signed_budget16 (d x a k v : ℝ) (hk : 0 < k)
    (hx : x^2 = 1+d) (hv : |v| ≤ a*x) :
    v - k*d ≤ k + a^2/(4*k) := by
  linarith [entropy_slope16 (a*x) v d k hv, entropy_budget16 a x k hk,
    congrArg (fun y : ℝ => k*y) hx]

theorem budget_scale16 (a b S : ℝ) (hb : 0 < b) (hS : 0 < S) :
    S * (b/S + a^2/(4*(b/S))) = b + (S*a)^2/(4*b) := by
  field_simp

theorem split_budget16 (a k d x v : ℝ) (hk : 0 < k)
    (hx : x^2 = 1+d) (hv : |v| ≤ a*x) :
    v - k*d ≤ -(k/2)*d + (k/2 + a^2/(4*(k/2))) := by
  linarith [signed_budget16 d x a (k/2) v (by positivity) hx hv]

theorem path_increments16 (f g e : ℕ → ℝ) (n : ℕ)
    (hs : ∀ i < n, f (i+1)-f i ≤ g i + e i) :
    f n - f 0 ≤ (∑ i ∈ Finset.range n, g i) + ∑ i ∈ Finset.range n, e i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h' := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    linarith [hs n (Nat.lt_succ_self n)]

theorem outcome_absorb16 (x y a b c r : ℝ) (ha : 0 ≤ a)
    (hx : x ≤ a*y+b) (hy : y ≤ r*x+c) (hr : a*r ≤ 1/2) (hz : 0 ≤ x) :
    x ≤ 2*(a*c+b) := by
  nlinarith [mul_le_mul_of_nonneg_left hy ha, mul_le_mul_of_nonneg_right hr hz]

theorem unitary_test16 (D m K : ℝ) (hK : 0 < K)
    (h : ∀ t : ℝ, 0 ≤ D + t*m + K*t^2/2) :
    m^2 ≤ 2*K*D := by
  have b := h (-m/K)
  field_simp at b
  nlinarith

theorem centered_split16 (v x y r s : ℝ)
    (hx : |x| ≤ r) (hy : |y| ≤ s) (h : v = x+y) :
    |v| ≤ r+s := by
  rw [h]
  exact (abs_add_le x y).trans (add_le_add hx hy)

end SpinCut
end
