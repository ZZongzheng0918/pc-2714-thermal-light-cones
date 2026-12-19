open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/- Algebraic cancellation, reflection parity and signed channel bounds. -/
section
variable {E : Type*} [Ring E]
def even20 (P X : E) : E := X + P*X*P
def odd20 (P X : E) : E := X - P*X*P

theorem parity_split20 (P X : E) : even20 P X + odd20 P X = X + X := by
  unfold even20 odd20
  abel

theorem even_id20 (P X : E) (h : P*P=1) :
    P*(even20 P X)*P = even20 P X := by
  unfold even20
  rw [mul_add, add_mul, show P*(P*X*P)*P=P*P*X*(P*P) by noncomm_ring, h, one_mul, mul_one]
  exact add_comm _ _

theorem odd_id20 (P X : E) (h : P*P=1) :
    P*(odd20 P X)*P = -odd20 P X := by
  unfold odd20
  rw [mul_sub, sub_mul, show P*(P*X*P)*P=P*P*X*(P*P) by noncomm_ring, h, one_mul, mul_one]
  abel

theorem generator_conjugate20 (P H X : E) (h : P*P=1) :
    P*(H*X-X*H)*P = (P*H*P)*(P*X*P)-(P*X*P)*(P*H*P) := by
  have hmul : ∀ U V : E, (P*U*P)*(P*V*P)=P*(U*V)*P := by
    intro U V
    calc
      _ = P*U*(P*P)*V*P := by noncomm_ring
      _ = _ := by rw [h,mul_one]; noncomm_ring
  rw [hmul,hmul,mul_sub,sub_mul]

theorem odd_comm20 (P H X : E) (h : P*P=1) (hh : P*H*P= -H)
    (hx : P*X*P=X) : P*(H*X-X*H)*P= -(H*X-X*H) := by
  rw [generator_conjugate20 P H X h,hh,hx]
  noncomm_ring

theorem even_comm20 (P H X : E) (h : P*P=1) (hh : P*H*P= -H)
    (hx : P*X*P= -X) : P*(H*X-X*H)*P=H*X-X*H := by
  rw [generator_conjugate20 P H X h,hh,hx]
  noncomm_ring

theorem diagonal_split20 (U X : E) :
    (1+U)*X*(1-U) + (1-U)*X*(1+U) = 2*(X-U*X*U) := by
  noncomm_ring

theorem signed_insertion20 (U X : E) :
    (1+U)*X*(1-U) - (1-U)*X*(1+U) = 2*(U*X-X*U) := by
  noncomm_ring
end

theorem sum_branch20 {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (a : ℝ) (h : ∀ i ∈ s, |f i| ≤ a) : |∑ i ∈ s, f i| ≤ (s.card : ℝ)*a := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum h : ∑ i ∈ s, |f i| ≤ ∑ _i ∈ s, a)

theorem positive_test20 {x y a : ℝ} (h : |x-y| ≤ a) : x ≤ y+a ∧ y ≤ x+a := by
  rcases abs_le.mp h with ⟨hl,hr⟩
  constructor <;> linarith

theorem pinching_bound20 {x y z : ℝ} (hy : 0 ≤ y) (h : 2*z=x+y) :
    x ≤ 2*z := by linarith

theorem center_drop20 {x y z : ℝ} (h : x ≤ y+z) (a : ℝ)
    (ha : x > a+z) : a < y := by linarith

theorem passage_density20 {N T B u A : ℝ} (hu : 0 < u) (hA : 0 < A)
    (h : N*B ≤ T) (he : B=A*u^2) : N*u ≤ T/u/A := by
  rw [le_div_iff₀ hA, le_div_iff₀ hu]
  rw [he] at h
  nlinarith

theorem passage_clock20 {T m : ℝ} (hT : 0 < T) (hm : 0 < m) :
    T/(T/m) = m := by field_simp

theorem epsilon_gate20 {a b d t : ℝ} (ha : a ≤ t/4) (hb : b ≤ t/4)
    (hd : d ≤ t/4) : a+b+d-t ≤ -t/4 := by linarith

theorem gate_order20 {B : ℕ → Finset ℕ} {k m : ℕ} {w : List ℕ}
    (h : w.length < m*k) : (run20 B k (0,∅) w).1 < m :=
  lt_of_not_ge (fun he => (not_le.mpr h) (distinct_cost20 B k w he))

theorem order_union20 {x y u v : ℝ} (h1 : |x| ≤ u) (h2 : |y| ≤ v) :
    |x+y| ≤ u+v := (abs_add_le x y).trans (add_le_add h1 h2)

theorem receiver_margin20 {t w c : ℝ} (hw : 0 < w)
    (h : t^2 ≤ c*w) : t^2/w ≤ c := (div_le_iff₀ hw).mpr h

theorem release_time20 {t u a : ℝ} (h : u ≤ t) (ha : t-u ≤ a) :
    0 ≤ t-u ∧ t-a ≤ u := by constructor <;> linarith

theorem freeze_transfer20 {m w h d b : ℝ} (h0 : 0 ≤ m)
    (h1 : w ≤ m*h) (h2 : h ≤ b+d) : w ≤ m*b+m*d := by
  rw [← mul_add]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 h0)

end SpinCut
end
