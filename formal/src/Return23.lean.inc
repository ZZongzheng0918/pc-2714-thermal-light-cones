open scoped BigOperators
noncomputable section
namespace ReturnChannels23

theorem bath_exponential {a b β : ℝ} :
    Real.exp (β*(a-b)) * Real.exp (-β*a) = Real.exp (-β*b) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem bath_contraction {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (w : ι → κ → ℝ) (β : ℝ)
    (h : ∀ j ∈ t, ∑ i ∈ s, w i j ≤ 1) :
    (∑ j ∈ t, ∑ i ∈ s, Real.exp (β*(a i-b j)) * (Real.exp (-β*a i)*w i j)) ≤
       ∑ j ∈ t, Real.exp (-β*b j) := by
  refine Finset.sum_le_sum ?_
  intro j hj
  simp_rw [← mul_assoc, bath_exponential]
  rw [← Finset.mul_sum]
  simpa using mul_le_mul_of_nonneg_left (h j hj) (Real.exp_pos (-β*b j)).le

theorem bath_tail {ι : Type*} (s : Finset ι) (b w : ι → ℝ) (β u M : ℝ)
    (h : 0 ≤ β) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hM : (∑ i ∈ s, Real.exp (β*b i)*w i) ≤ M) :
    (∑ i ∈ s.filter (fun i => u ≤ b i), w i) ≤ Real.exp (-(β*u))*M := by
  have h0 := mul_le_mul_of_nonneg_left hM (Real.exp_pos (-(β*u))).le
  refine le_trans ?_ h0
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [← mul_assoc, ← Real.exp_add]
  split_ifs with hu
  · have ha : 1 ≤ Real.exp (-(β*u)+β*b i) := by
      exact Real.one_le_exp_iff.mpr (by nlinarith)
    exact le_mul_of_one_le_left (hw i hi) ha
  · exact mul_nonneg (Real.exp_pos _).le (hw i hi)

theorem joint_average {ι : Type*} (s : Finset ι) (p g : ι → ℝ) (M : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (h1 : (∑ i ∈ s, p i) = 1)
    (hg : ∀ i ∈ s, g i ≤ M) :
    (∑ i ∈ s, p i*g i) ≤ M := by
  calc
    _ ≤ ∑ i ∈ s, p i*M :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hg i hi) (hp i hi)
    _ = _ := by rw [← Finset.sum_mul,h1,one_mul]

theorem thermal_split {x y d Δ : ℝ} (hd : d ≤ Δ/6) (hx : x ≤ d)
    (hy : y < Δ/3) : x+y < Δ/2 := by linarith

theorem approximate_trace {x ε m r : ℝ} (hε : 0 ≤ ε) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hp : x^2 ≤ ε*x + m*r) : x ≤ ε + Real.sqrt (m*r) := by
  have h1 := Real.sq_sqrt (mul_nonneg hm hr)
  have h2 := Real.sqrt_nonneg (m*r)
  by_contra! hx
  have h3 := mul_pos (show 0 < x-ε-Real.sqrt (m*r) by linarith)
    (show 0 < x+Real.sqrt (m*r) by linarith)
  nlinarith [mul_nonneg hε h2]

theorem schmidt_pair {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x^2 ≤ a*b) : 2*x ≤ a+b := by
  by_contra! h
  nlinarith [sq_nonneg (a-b), mul_pos (show 0 < 2*x-(a+b) by linarith) (show 0 < 2*x+(a+b) by linarith)]

theorem product_marginal {ι : Type*} (s : Finset ι) (p a b : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (hb0 : ∀ i ∈ s, 0 ≤ b i)
    (ha : (∑ i ∈ s, a i) ≤ 1) (hb : (∑ i ∈ s, b i) ≤ 1)
    (h : ∀ i ∈ s, p i ^2 ≤ a i*b i) :
    (∑ i ∈ s, p i) ≤ 1 := by
  have hs : (∑ i ∈ s, 2*p i) ≤ ∑ i ∈ s, (a i+b i) :=
    Finset.sum_le_sum fun i hi => schmidt_pair (ha0 i hi) (hb0 i hi) (h i hi)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  linarith

theorem product_columns {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (p a b : ι → κ → ℝ)
    (ha0 : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ a i j) (hb0 : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ b i j)
    (ha : ∀ i ∈ s, (∑ j ∈ t, a i j) ≤ 1)
    (hb : ∀ i ∈ s, (∑ j ∈ t, b i j) ≤ 1)
    (h : ∀ i ∈ s, ∀ j ∈ t, p i j ^2 ≤ a i j*b i j) :
    (∑ i ∈ s, ∑ j ∈ t, p i j) ≤ (s.card : ℝ) := by
  calc
    _ ≤ ∑ _i ∈ s, (1:ℝ) :=
      Finset.sum_le_sum fun i hi =>
        product_marginal t (p i) (a i) (b i) (ha0 i hi) (hb0 i hi) (ha i hi) (hb i hi) (h i hi)
    _ = _ := by simp

theorem ky_column {a b D r : ℝ} (hr : r ≤ 3*D/8) :
    a+D-(|b|+r) ≥ a-|b|+5*D/8 := by linarith

theorem exterior_sum {ι : Type*} (s : Finset ι) (d x r : ι → ℝ)
    (a : ℝ) (h : ∀ i ∈ s, a+(5/8)*d i ≤ x i-r i) :
    (s.card : ℝ)*a + (5/8)*(∑ i ∈ s, d i) ≤
            (∑ i ∈ s, x i) - (∑ i ∈ s, r i) := by
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
      Finset.sum_sub_distrib] at hs
  exact hs

theorem ring_gap :
    4*((1000+176+64+31+17+11+7+5:ℝ)/1000) > 26/5 := by norm_num

theorem marked_ball {J h γ m : ℝ} (hh : h ≤ J/4)
    (hm : 0 ≤ m) (hm' : m ≤ 2*J/5) (hg : γ ≤ 3/8) :
    h+γ*m ≤ 2*J/5 := by nlinarith

theorem exponential_majorant :
    (4:ℝ)/13 + (4/13)^2/2/(1-4/39) < 3/8 := by norm_num

theorem purity_bound {ι : Type*} (s : Finset ι) (p : ι → ℝ) (m : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∀ i ∈ s, p i ≤ m) :
    (∑ i ∈ s, p i^2) ≤ m*∑ i ∈ s, p i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hm i hi) (hp i hi)

theorem parity_reward {a b : ℝ} (h : a + b = 1) (hn : 0 ≤ a - b) :
    1/2 ≤ a := by linarith

theorem merge_price {w x : ℝ} (hw : 0 ≤ w) (hx : w/2 ≤ x) :
    w/(2+w) ≤ x/(1+x) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem adjacent_gaps {k m r G : ℝ} (hr : 0 < r) (hk : 3 ≤ k)
    (hm : 2*m < k*r) (hg : 4*r*G ≤ m) : k/2 ≤ k-1-G := by
  have hh : G < k/8 := by
    apply lt_of_mul_lt_mul_left _ hr.le
    nlinarith
  linarith

theorem time_exponents :
    (31:ℝ)/20 - 2*(11/20) - 5*(1/12) = 1/30 ∧
    (1:ℝ)-2*(11/20) = -1/10 ∧ (6:ℝ)-144/12 = -6 ∧
    (144:ℝ)-150 = -6 ∧ ((1:ℝ)/2)/(1-1/2) = 1 := by norm_num

theorem split_slack :
    3*(1/65536:ℝ)/4+(1-1/65536) ≤ 1-1/262144 ∧
    (1:ℝ)/16 < 1/8 ∧ (1:ℝ)/8 < 1/4 := by norm_num

theorem short_factor_gain {u : ℝ} (hu : u ≤ 1) :
    1 - 2*u*(1/4) ≥ 1/2 ∧ 1-u*(1/4) ≥ 3/4 := by constructor <;> linarith

theorem layer_recursion {q e c x y z : ℝ}
    (h₁ : x ≤ q + c*e/4)
    (h₂ : y ≤ (1-c)*e)
    (h₃ : z ≤ 3*c*e/4) : x+y+z ≤ q+e := by linarith

theorem order_recursion {a b f g d x y w v : ℝ}
    (hx : x ≤ f) (hy : y ≤ a*(b+g)) (hw : w ≤ (1+a)*g)
    (hv : v ≤ d) :
    x+y+w+v ≤ f+g+a*(b+2*g)+d := by linarith

theorem order_absorb {k c z y a b d : ℝ}
    (ha : a ≤ k*z*(1+(1-c)*y))
    (hb : b ≤ k*z*c*y/2) (hd : d ≤ k*z*c*y/2) :
    a+b+d ≤ k*z*(1+y) := by linarith

theorem three_level_obstruction {s d : ℝ}
    (hs : s < 31421/10000) (hd : 52585/10000 < d) :
    s/d < 3/5 ∧ s < (5/8)*d := by
  constructor
  · apply (div_lt_iff₀ (by linarith : 0 < d)).mpr
    linarith
  · linarith

theorem conditioned_mass {high low bound : ℝ} (h : high ≤ bound)
    (eps : ℝ) (he : bound ≤ eps * (high + low)) :
    (1-eps)*(high+low) ≤ low := by nlinarith

theorem bounded_column_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (m M : ℝ) (hn : ∀ i ∈ s, 0 ≤ x i) (hm : ∀ i ∈ s, x i ≤ m)
    (ha : 0 ≤ m) (hc : (∑ i ∈ s, x i) ≤ M) :
    (∑ i ∈ s, x i ^ 2) ≤ m * M := by
  exact le_trans (purity_bound s x m hn hm) (mul_le_mul_of_nonneg_left hc ha)

end ReturnChannels23
end
