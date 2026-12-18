open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

theorem protected_budget16 {a b c d k x r : ℝ} (hk : 0 < k) (hx : x^2 = 1+d)
    (ha : |a| ≤ b*x) (hc : c ≤ a+r-k*d) :
    c ≤ r + (k + b^2/(4*k)) := by
  linarith [signed_budget16 d x b k a hk hx ha]

theorem cumulative_grid16 {β C E : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1/2)
    (hc : 0 ≤ C) (f : ℕ → ℝ)
    (h0 : f 0 ≤ E) (step : ∀ i, f (i+1) ≤ C + β*f i) (n : ℕ) :
    f n ≤ 2*C + β^n*E := by
  induction n with
  | zero => simp only [pow_zero, one_mul]; linarith
  | succ n ih =>
    rw [pow_succ']
    nlinarith [step n, mul_le_mul_of_nonneg_left ih hβ,
      mul_le_mul_of_nonneg_right h hc]

theorem square_root_charge16 (x y z : ℝ) :
    (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]

theorem grid_gain16 (u g : ℝ) (hp : 0 < 1+u)
    (h : 1/(1+u) < g) : 0 < g*(1+u)-1 := by
  exact sub_pos.mpr ((div_lt_iff₀ hp).mp h)

theorem grid_charge16 {f t b e : ℝ} (hf : 0 ≤ f) (ht : 0 ≤ t)
    (h : f*t ≤ b) (he : 0 < e) :
    (t*f)^2/e ≤ b^2/e := by
  apply div_le_div_of_nonneg_right _ he.le
  rw [mul_comm t f]
  nlinarith [mul_le_mul h h (mul_nonneg hf ht) ((mul_nonneg hf ht).trans h)]

theorem protected_inheritance16 {q δ : ℝ} (h : 0 < δ) (n : ℕ) :
    q + (n:ℝ)*δ < q + ((n+1:ℕ):ℝ)*δ := by
  push_cast
  linarith

theorem uniform_example16 :
    let u : ℝ := 1/4
    let g : ℝ := 17/20
    1/(1+u) < g ∧ g*(1+u)-1 = 1/16 ∧ 1-2*u = 2*u := by
  norm_num

theorem shift_reserve16 (x v S l : ℝ) (hl : 0 < l) :
    x + v*S < x + l/4 + v*S ∧ x+l/4+v*S < x+l/2+v*S := by
  constructor <;> linarith

end SpinCut
end
