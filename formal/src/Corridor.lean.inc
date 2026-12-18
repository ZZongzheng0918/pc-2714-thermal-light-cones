open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

theorem critical_band16 (u : ℝ) :
    1-u < 1/2+u ↔ 1/4 < u := by constructor <;> intro h <;> linarith

theorem cutoff_gap16 (u g : ℝ) :
    2-2*g*(1/2+u) < 2*u ↔ 1-u < g*(1/2+u) := by
  constructor <;> intro h <;> linarith

theorem midpoint_s16 (u : ℝ) (hu : 1/4 < u) :
    let d := ((1-u)+(1/2+u))/2
    1-u < d ∧ d < 1/2+u := by
  dsimp
  constructor <;> linarith

theorem gate_exponent16 (g u : ℝ) (hu : 0 < u) (hg : 1-u < g*(1/2+u)) :
    max 0 (2-2*g*(1/2+u)) < 2*u := by
  exact max_lt (by linarith) ((cutoff_gap16 u g).mpr hg)

theorem tail_split16 {a b d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ≤ d + r) :
    b*a^2 ≤ 2*b*(d^2+r^2) := by
  have h' : a^2 ≤ 2*(d^2+r^2) := by
    nlinarith [mul_le_mul h h ha (ha.trans h),sq_nonneg (d-r)]
  nlinarith [mul_le_mul_of_nonneg_left h' hb]

theorem field_example16 :
    let u : ℝ := 2/5
    let g : ℝ := 7/10
    2-2*g*(1/2+u) = 37/50 ∧ 2*u = 4/5 ∧ g*(1+u) < 1 := by
  norm_num

theorem strong_field_example16 :
    let u : ℝ := 1/3
    let g : ℝ := 9/10
    2-2*g*(1/2+u) = 1/2 ∧ 2*u = 2/3 := by
  norm_num

theorem sweep_bounds16 {S R : ℕ} (h : R ≤ S) (a : ℕ) :
    a ≤ a+(R-a%R) ∧ a+(R-a%R) ≤ a+S := by
  omega

theorem sweep_multiple16 {R : ℕ} (a : ℕ) (h : 0 < R) :
    R ∣ a+(R-a%R) := by
  have h' := Nat.mod_lt a h
  have hz := Nat.mod_add_div a R
  refine ⟨a/R+1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem bounded_block16 (t r a b : ℝ) (ht : 0 ≤ t)
    (ha : |a| ≤ t) (hb : |b| ≤ r) : |a*b| ≤ t*r := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ht

end SpinCut
end
