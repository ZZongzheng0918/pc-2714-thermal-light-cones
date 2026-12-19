noncomputable section
namespace EchoWork23

section Algebra
variable {A : Type*} [Ring A] {U V S : A}

theorem echo_involution (h : U * V = 1) (h' : V * U = 1) (hs : S * S = 1) :
    (V*S*U)*(V*S*U) = 1 := by
  calc
    _ = V * (S * (U*V) * S) * U := by simp only [mul_assoc]
    _ = 1 := by rw [h,mul_one,hs,mul_one,h']

theorem echo_transport (h : U * V = 1) (E : A) :
    (V*S*U)*(V*E*U)*(V*S*U) = V*(S*E*S)*U := by
  calc
    _ = V * (S * (U*V) * E * (U*V) * S) * U := by simp only [mul_assoc]
    _ = _ := by rw [h,mul_one,mul_one]

theorem echo_balance (h : U * V = 1) (hs : S * S = 1)
    (K : A) (hk : S*K = K*S) :
    K - (V*S*U)*K*(V*S*U) =
    (V*S*U)*(V*K*U-K)*(V*S*U)-(V*K*U-K) := by
  have h0 : S*K*S = K := by rw [hk,mul_assoc,hs,mul_one]
  rw [mul_sub,sub_mul,echo_transport h K,h0]
  abel

theorem recorded_effect (h : U * V = 1)
    (B E : A) (ht : S * E * S = B) (he : E*V = V*E) :
    (V*S*U)*E*(V*S*U) = V*B*U := by
  calc
    _ = V*S*(U*E*V)*S*U := by simp only [mul_assoc]
    _ = V*B*U := by
      rw [show U*E*V = E by rw [mul_assoc,he,← mul_assoc,h,one_mul]]
      simp only [← ht,mul_assoc]

theorem echo_probability (h : U * V = 1)
    (B E P Q : A) (ht : S*E*S = B) (he : E*V = V*E) (hp : P+Q=1)
    (f : A →+ ℝ) (error : ℝ)
    (hi : f ((V*S*U)*P*E*(V*S*U)) ≤ error)
    (lo : 0 ≤ f ((V*S*U)*Q*(1-E)*(V*S*U))) :
    f (V*B*U) ≤ f ((V*S*U)*Q*(V*S*U)) + error := by
  rw [← recorded_effect h B E ht he]
  have eq : (V*S*U)*E*(V*S*U) =
       (V*S*U)*P*E*(V*S*U) + (V*S*U)*Q*E*(V*S*U) := by
    rw [← add_mul,← add_mul,← mul_add,hp,mul_one]
  rw [eq,map_add]
  rw [mul_sub,mul_one,sub_mul,map_sub] at lo
  linarith

theorem mean_loss (W K Q : A) (f : A →+ ℝ) (d : ℝ)
    (hd : 0 < d) (h : d*f (W*Q*W) ≤ f (W*K*W))
    (E : A) (ε : ℝ) (he : f E ≤ f (W*Q*W) + ε) :
    f E ≤ f (W*K*W)/d + ε := by
  have hm : f (W*Q*W) ≤ f (W*K*W)/d := by
    rw [le_div_iff₀ hd,mul_comm]
    exact h
  linarith

theorem current_identity (H R B : A) (h : (H+B)*R = R*(H+B)) :
    H*R-R*H = R*B-B*R := by
  rw [add_mul,mul_add] at h
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (R*B)]; exact h)

end Algebra

theorem entropy_balance {D total before after extra : ℝ}
    (a : D + after ≤ total) (b : total ≤ before + extra) :
    D ≤ before - after + extra := by linarith

theorem current_signed {ι : Type*} (I : Finset ι) (a b c : ι → ℝ) (x y r : ℝ)
    (h : x = y + ∑ i ∈ I, c i*(a i-b i))
    (e : ∀ i ∈ I, c i*(a i-b i) ≤ r) :
    x ≤ y + (I.card:ℝ)*r := by
  rw [h]
  apply add_le_add le_rfl
  simpa using Finset.sum_le_sum e

theorem unmeasured_tail {ι : Type*} (I : Finset ι)
    (mass cost : ι → ℝ) (d : ℝ)
    (hd : 0 < d) (hm : ∀ i ∈ I, 0 ≤ mass i)
    (hc : ∀ i ∈ I, 0 ≤ cost i) :
    (∑ i ∈ I.filter (fun i => d ≤ cost i), mass i) ≤
       (∑ i ∈ I, cost i * mass i) / d := by
  rw [le_div_iff₀ hd,Finset.sum_filter,Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  split_ifs with h
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h (hm i hi)
  · rw [zero_mul]
    exact mul_nonneg (hc i hi) (hm i hi)

theorem imaginary_square {a x : ℝ} (ha : 0 < a) :
    a^2 + x^2 ≤ (a + x^2/(2*a))^2 := by
  have h : 2*a*(x^2/(2*a)) = x^2 := by field_simp
  nlinarith [sq_nonneg (x^2/(2*a))]

theorem current_square {j a b : ℝ} (hb : 0 < b)
    (hx : ∀ x : ℝ, x*j ≤ a+b*x^2) :
    j^2 ≤ 4*a*b := by
  have h := hx (j/(2*b))
  field_simp at h
  nlinarith

theorem rate_absorption (x y : ℝ) :
    x*y - y^2 ≤ x^2/4 := by nlinarith [sq_nonneg (x-2*y)]

theorem weight_absorption (x y : ℝ) : x*y ≤ (x^2+y^2)/2 := by
  nlinarith [sq_nonneg (x-y)]

theorem endpoint_linear {q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (s z a : ℝ) :
    q*(a*z + a*(-z+s/q)) + r*(a*(z-s/r)-a*z) = 0 := by
  field_simp
  ring

theorem exponent_pair {q : ℝ} (hq : 0 < q) :
    q+(1/2-2*q) = 1/2-q ∧ q+(1/2-q) = 1/2 ∧ 0 < 2*q := by
  constructor
  · ring
  constructor
  · ring
  linarith

theorem log_gain {r k shift b : ℝ} (hr : 0 ≤ r)
    (hk : k ≤ b) (h : b ≤ shift) :
    r*(k-2*shift) ≤ -r*shift := by
  nlinarith [mul_le_mul_of_nonneg_left (le_trans hk h) hr]

theorem geometric_trials {b m n : ℝ} 
    (h : b ≤ 1/2) (hn : n ≤ m+b*n) (hn' : 0 ≤ n) :
    n ≤ 2*m := by nlinarith

theorem change_sign (w s t a b : ℝ) (hs : s = -t*w) :
    2*s*(a-b) = 2*t*w*(b-a) := by rw [hs]; ring

end EchoWork23
end
