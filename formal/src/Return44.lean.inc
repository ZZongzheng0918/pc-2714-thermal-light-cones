noncomputable section
namespace Return44

theorem split_difference (x y a : ℝ) :
    x-a*y = ((1+a)*(x-y)+(1-a)*(x+y))/2 := by ring

theorem small_difference {x y b : ℝ} (hx : |x| ≤ b/2)
    (hy : |y| ≤ b/2) : |x-y| ≤ b := by
  calc
    _ ≤ |x|+|y| := abs_sub x y
    _ ≤ b := by linarith

theorem small_sum {x y b : ℝ} (hx : |x| ≤ b/2)
    (hy : |y| ≤ b/2) : |x+y| ≤ b := by
  calc
    _ ≤ |x|+|y| := abs_add_le x y
    _ ≤ b := by linarith

theorem tail_event {x y b : ℝ} (h : b < |x-y| ∨ b < |x+y|) :
    b/2 < |x| ∨ b/2 < |y| := by
  by_contra! he
  rcases h with h | h
  · exact (not_lt.mpr (small_difference he.1 he.2)) h
  · exact (not_lt.mpr (small_sum he.1 he.2)) h

theorem left_prefix {A : Type*} [Ring A] (P Q : A) (hp : P*P=P) :
    P*(P*(1-Q))=P*(1-Q) := by rw [← mul_assoc,hp]

theorem back_return {A : Type*} [Ring A] (T U X V : A) (h : U*V=1) :
    T*(U*(V*X))=T*X := by rw [← mul_assoc U V X,h,one_mul]

theorem backward_square {A : Type*} [Ring A] (T U V X Y : A) :
    (X*T*U)*(V*T*Y)=X*(T*(U*V)*T)*Y := by simp only [mul_assoc]

theorem time_average (a b : ℝ) : (a-b)^2 = a^2+b^2-2*a*b := by ring

theorem positive_return {a x y d : ℝ} (h : a^2 ≤ x+y) (h' : y ≤ d) :
    a^2-d ≤ x := by linarith

theorem near_return {a x y d : ℝ} (h : a^2 ≤ x+y) (h' : y ≤ d)
    (hd : 2*d ≤ a^2) : a^2/2 ≤ x := by linarith

theorem positive_area {a b c p z : ℝ} (h : a ≤ b*p+c) (hc : c ≤ z) :
    a-z ≤ b*p := by linarith

theorem window_mass {ι : Type*} (s : Finset ι) (p a : ι → ℝ)
    {b : ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (ha : ∀ i ∈ s, a i ≤ b) :
    ∑ i ∈ s, p i*a i ≤ (∑ i ∈ s, p i)*b := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (hp i hi)

theorem rare_spread {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    {a b : ℝ} (hp : ∀ i ∈ s, p i ≤ b) (ha : a ≤ ∑ i ∈ s, p i) :
    a ≤ (s.card : ℝ)*b := by
  calc
    _ ≤ ∑ i ∈ s, p i := ha
    _ ≤ ∑ _ ∈ s, b := Finset.sum_le_sum hp
    _ = _ := by simp

theorem square_shell {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) :
    d*a^2 ≤ d*b^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hd

theorem time_pair {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 = ∑ i ∈ s, ∑ j ∈ s, f i * f j := by
  rw [sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.mul_sum s f (f i)

theorem sparse_removal {a b c d : ℝ} (h : a ≤ b+c+d)
    (h' : 4*(c+d) ≤ a) : 3*a/4 ≤ b := by linarith

theorem defective_fit {a b c : ℝ} (h : a ≤ b+c) (hc : c ≤ a/2) :
    a/2 ≤ b := by linarith

end Return44
end
