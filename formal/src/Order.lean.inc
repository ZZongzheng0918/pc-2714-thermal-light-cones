open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

section
variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]

theorem order_push15 (x y b c d : E)
    (hl : -b ≤ x - y) (hr : x - y ≤ b)
    (hd : b - c ≤ d) :
    -(c+d) ≤ x-y ∧ x-y ≤ c+d := by
  have h₁ : b ≤ c + d := by
    rw [add_comm]
    exact sub_le_iff_le_add.mp hd
  exact ⟨(neg_le_neg h₁).trans hl,hr.trans h₁⟩

theorem order_sum15 (x y z b c : E)
    (hx : -b ≤ x-y) (hx' : x-y ≤ b)
    (hy : -c ≤ y-z) (hy' : y-z ≤ c) :
    -(b+c) ≤ x-z ∧ x-z ≤ b+c := by
  have h : x-z = x-y+(y-z) := by abel
  rw [h, neg_add]
  exact ⟨add_le_add hx hy,add_le_add hx' hy'⟩
end

def orderCost15 (n f : ℝ) := 2*f + 4*n*f + n^2

theorem order_double15 (n f : ℝ) :
    (1+n)*f + (n+f)*n + f*(1+2*n) = orderCost15 n f := by
  unfold orderCost15
  ring

theorem order_mono15 {n f a b : ℝ} (hn : 0 ≤ n) (hf : 0 ≤ f)
    (ha : n ≤ a) (hb : f ≤ b) :
    orderCost15 n f ≤ orderCost15 a b := by
  unfold orderCost15
  have h := mul_le_mul ha hb hf (hn.trans ha)
  have h' := mul_le_mul ha ha hn (hn.trans ha)
  nlinarith

theorem order_far15 {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ 1/1024) :
    (1+2*t)*(1+64*(1+2*t)*t) ≤ 1+68*t := by
  have h : 0 ≤ t^2 := sq_nonneg _
  have k := mul_le_mul_of_nonneg_right hs h
  nlinarith [mul_le_mul_of_nonneg_right hs ht]

theorem order_step15 {t n f : ℝ} (ht : 0 ≤ t) (hs : t ≤ 1/1024)
    (hn : 0 ≤ n) (hf : 0 ≤ f) (ha : n ≤ 2*t^3) (hb : f ≤ t^4*(1+68*t)) :
    orderCost15 n f ≤ 2*t^4*(1+70*t) := by
  apply (order_mono15 hn hf ha hb).trans
  unfold orderCost15
  have h5 : 0 ≤ t^5 := by positivity
  have h6 : 0 ≤ t^6 := by positivity
  have h7 : 0 ≤ t^7 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hs h5,
    mul_le_mul_of_nonneg_right hs h6, mul_le_mul_of_nonneg_right hs h7]

theorem order_root15 {x : ℝ} (hx : 0 ≤ x) (h : x^4 = 2) :
    (70:ℝ) ≤ 64*x := by
  by_contra! hc
  have h' : x ≤ 70/64 := by linarith
  have h'' := pow_le_pow_left₀ hx h' 4
  norm_num at h''
  linarith

theorem order_rate_floor15 {x y A N D : ℝ} (hx : 0 < x) (hy : x*y + A ≥ N)
    (h : D ≤ N-A) : D/x ≤ y := by
  rw [div_le_iff₀ hx]
  nlinarith

end SpinCut
end
