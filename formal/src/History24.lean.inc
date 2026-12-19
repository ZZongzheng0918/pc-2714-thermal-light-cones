open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace ConditionedHistory24

/-- The rows and the columns may have different index sets. -/
theorem signed_balance {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : κ → ι → ℝ) (p : ι → ℝ) (q : κ → ℝ)
    (f : ι → ℝ) (g : κ → ℝ)
    (hp : ∀ i ∈ s, (∑ j ∈ t, a j i) = p i)
    (hq : ∀ j ∈ t, (∑ i ∈ s, a j i) = q j) :
    (∑ j ∈ t, g j * q j) - (∑ i ∈ s, f i * p i) =
      ∑ j ∈ t, ∑ i ∈ s, (g j-f i) * a j i := by
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro j hj
    rw [← Finset.mul_sum, hq j hj]
  · rw [Finset.sum_comm (s := t) (t := s)]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← Finset.mul_sum, hp i hi]

theorem transport_balance {E ι κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (t : Finset κ)
    (a : ι → E) (b : κ → E) (f : ι → ℝ) (g : κ → ℝ)
    (hv : (∑ i ∈ s, a i) = ∑ j ∈ t, b j)
    (ha : ∀ i ∈ s, ⟪∑ k ∈ s, a k, a i⟫ = ‖a i‖ ^ 2)
    (hb : ∀ j ∈ t, ⟪b j, ∑ k ∈ t, b k⟫ = ‖b j‖ ^ 2) :
    (∑ j ∈ t, g j * ‖b j‖ ^ 2) - (∑ i ∈ s, f i * ‖a i‖ ^ 2) =
      ∑ j ∈ t, ∑ i ∈ s, (g j-f i) * ⟪b j, a i⟫ := by
  apply signed_balance
  · intro i hi
    rw [← sum_inner, ← hv, ha i hi]
  · intro j hj
    rw [← inner_sum, hv, hb j hj]

theorem boundary_balance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b v : E) (ha : ⟪v,a⟫ = ‖a‖ ^ 2) (hb : ⟪b,v⟫ = ‖b‖ ^ 2) :
    ‖b-a‖ ^ 2 = ⟪v-b,a⟫ + ⟪b,v-a⟫ := by
  rw [norm_sub_sq_real, inner_sub_left, inner_sub_right, ha, hb]
  ring

theorem cross_cost {ι : Type*} (s : Finset ι) (p g : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ p i) (G : ℝ)
    (hg : ∀ i ∈ s, |g i| ≤ G) :
    |∑ i ∈ s, p i * g i| ≤ (∑ i ∈ s, p i)*G := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [abs_mul, abs_of_nonneg (hc i hi)]
  exact mul_le_mul_of_nonneg_left (hg i hi) (hc i hi)

theorem drift_cancel {ι : Type*} (s : Finset ι) (p g : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    let d := (∑ i ∈ s, p i * g i)/(∑ i ∈ s, p i)
    (∑ i ∈ s, p i * (g i-d)) = 0 := by
  dsimp only
  by_cases h : (∑ i ∈ s, p i) = 0
  · have hv := (Finset.sum_eq_zero_iff_of_nonneg hp).mp h
    exact Finset.sum_eq_zero fun i hi => by rw [hv i hi, zero_mul]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [mul_div_cancel₀ _ h, sub_self]

theorem drift_bound {ι : Type*} (s : Finset ι) (p g : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) {G : ℝ} (hG : 0 ≤ G)
    (hg : ∀ i ∈ s, |g i| ≤ G) :
    |(∑ i ∈ s, p i * g i)/(∑ i ∈ s, p i)| ≤ G := by
  have hm := Finset.sum_nonneg hp
  rcases hm.eq_or_lt with h | h
  · rw [← h, div_zero, abs_zero]
    exact hG
  rw [abs_div, abs_of_pos h, div_le_iff₀ h, mul_comm G]
  exact cross_cost s p g hp G hg

theorem window_lower_mass {ι : Type*} (s : Finset ι) (p f : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hf : ∀ i ∈ s, 0 ≤ f i)
    (a : ℝ) (ha : 0 < a) :
    (∑ i ∈ s.filter (fun i => a ≤ f i), p i) ≤
      (∑ i ∈ s, p i * f i)/a := by
  rw [le_div_iff₀ ha, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_le_sum ?_
  intro i hi
  split_ifs with ht
  · exact mul_le_mul_of_nonneg_left ht (hp i hi)
  · exact mul_nonneg (hp i hi) (hf i hi)

theorem discard_second_order {p c d : ℝ} (h : |p - c| ≤ d) (hp : 0 ≤ p) :
    p^2 ≤ p*c+p*d := by
  nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp h).2 hp]

theorem absorb_gain {x y a r : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hs : a ≤ 1/4) (hr : 0 ≤ r)
    (h : y-x ≤ a*(x+2*y)+r) :
    y ≤ (1+6*a)*x+2*r := by
  apply le_of_mul_le_mul_left _ (show 0 < 1-2*a by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg ha hx),
    mul_nonneg (sub_nonneg.mpr hs) hr]

theorem weighted_path (m e : ℕ → ℝ) (N : ℕ) (b : ℝ)
    (hb : 0 < b)
    (h : ∀ i < N, m (i+1) ≤ b * m i + e i) :
    m N / b ^ N ≤ m 0 + ∑ i ∈ Finset.range N, e i / b ^ (i+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hx := ih (fun i hi => h i (by omega))
    rw [Finset.sum_range_succ, ← add_assoc]
    refine le_trans ?_ (add_le_add_left hx _)
    have ht := div_le_div_of_nonneg_right (h n (by omega)) (pow_nonneg hb.le (n+1))
    rw [add_div, pow_succ, mul_comm b (m n), mul_div_mul_right _ _ hb.ne'] at ht
    simpa only [pow_succ] using ht

theorem conditional_charge (d₀ d₁ d₂ : ℝ) :
    d₂-d₀ = d₂-d₁-(d₀-d₁) := by ring

theorem variance_split (x y : ℝ) :
    (x^2-y^2)/2+x^2/2-y^2/2 = x^2-y^2 := by ring

theorem order_error (d q L : ℝ) :
    -d^2/2 + q*L*d ≤ q^2*L^2/2 := by
  nlinarith [sq_nonneg (d-q*L)]

theorem hybrid_min {Q a b c β z : ℝ} (hβ : z ≤ β)
    (ha : a ≤ Q) (hb : b ≤ c + (β-z)*a) :
    b ≤ c + (β-z)*Q := by
  exact le_trans hb (add_le_add_right (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hβ)) _)

theorem bridge_left {G : Type*} [Group G] (x y : G) :
    y⁻¹*x*x⁻¹*y = 1 := by group

theorem bridge_right {G : Type*} [Group G] (x y : G) :
    y⁻¹*y*x⁻¹*x = 1 := by group

theorem bridge_order {G : Type*} [Group G] (u x y z : G) :
    y*(y⁻¹*u*x⁻¹*z)*(z⁻¹*x) = u := by group

/-- Signed population derivatives can be centered freely. -/
theorem center_pop {ι : Type*} (s : Finset ι) (d x : ι → ℝ) (z : ℝ)
    (hd : ∑ i ∈ s, d i = 0) :
    (∑ i ∈ s, d i * x i) = ∑ i ∈ s, d i * (x i - z) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hd, zero_mul, sub_zero]

theorem order_pop {ι : Type*} (s : Finset ι) (d p x : ι → ℝ) (a z : ℝ)
    (hd : ∑ i ∈ s, d i = 0) (hp : ∀ i ∈ s, |d i| ≤ a * p i) :
    |∑ i ∈ s, d i * x i| ≤ a * ∑ i ∈ s, p i * |x i - z| := by
  rw [center_pop s d x z hd, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hp i hi) (abs_nonneg _)

theorem two_signs {x a c u v r t : ℝ} (ha : 0 < a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : r ≤ c) (ht : t ≤ c)
    (hp : u = x / a + r) (hm : v = -x / a + t) :
    |x| ≤ a*c := by
  rw [neg_div] at hm
  have h₁ : x/a ≤ c := by linarith
  have h₂ : -x/a ≤ c := by rw [neg_div]; linarith
  rw [mul_comm]
  exact abs_le.mpr ⟨by linarith [(div_le_iff₀ ha).mp h₂], (div_le_iff₀ ha).mp h₁⟩

theorem split_error {j p i e₁ e₂ e₃ b : ℝ}
    (he : j = p+i+e₁+e₂+e₃) (h₁ : |e₁| ≤ b)
    (h₂ : |e₂| ≤ b) (h₃ : |e₃| ≤ b) : |j-p-i| ≤ 3*b := by
  rw [abs_le] at *
  constructor <;> linarith

theorem inside_lower {j p i e d : ℝ} (h : |j-p-i| ≤ e) (hp : |p| ≤ d) :
    j-d-e ≤ i := by
  linarith [(abs_le.mp h).2, (abs_le.mp hp).2]

theorem population_or_internal {j p i e d c a : ℝ} (ha : 0 < a)
    (h : |j-p-i| ≤ e) (hp : |p| ≤ a*d) (hi : |i| ≤ a*c) :
    (j-e)/(2*a) ≤ d ∨ (j-e)/(2*a) ≤ c := by
  have h₀ : j-e ≤ a*d+a*c := by
    linarith [inside_lower h hp, (abs_le.mp hi).2]
  rcases le_total d c with hc | hc
  · right
    apply (div_le_iff₀ (by positivity : 0 < 2*a)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hc ha.le]
  · left
    apply (div_le_iff₀ (by positivity : 0 < 2*a)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hc ha.le]

theorem reservoir_from_order {j a C D : ℝ} (ha : 0 < a)
    (hj : |j| ≤ a*(D+C)) : |j|/a-C ≤ D := by
  have h := (div_le_iff₀ ha).mpr (show |j| ≤ (D+C)*a by linarith)
  linarith

theorem capacity_lower {m v n c C b : ℝ}
    (hm : 0 < m) (hv : 0 ≤ v) (hc : 0 ≤ c) (hC : 0 < C)
    (hs : c*m ≤ b) (hh : b^2 ≤ v*n) (hn : n ≤ C*m) :
    c^2/C*m ≤ v := by
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ c*m) hs 2
  have h₂ := mul_le_mul_of_nonneg_left hn hv
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  apply le_of_mul_le_mul_right _ hm
  nlinarith

theorem speed_length {M S D m J : ℝ}
    (hD : 0 < D) (hm : 0 < m) (hJ : 0 ≤ J)
    (h₁ : M ≤ J*S) (h₂ : D*S ≤ 2*m) :
    M/m ≤ 2*J/D := by
  rw [div_le_div_iff₀ hm hD]
  nlinarith [mul_le_mul_of_nonneg_right h₁ hD.le,
    mul_le_mul_of_nonneg_left h₂ hJ]

theorem flux_absorb {x y J D v : ℝ} (hx : x^2*D ≤ 2*J)
    (hy : y^2*v ≤ 2*J) (hD : 0 ≤ D) (hv : 0 ≤ v) (hJ : 0 ≤ J) :
    |x*y| * Real.sqrt (D*v) ≤ 2*J := by
  have h := mul_le_mul hx hy (by positivity) (by positivity)
  have hsq : (|x*y| * Real.sqrt (D*v))^2 ≤ (2*J)^2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    nlinarith
  nlinarith

theorem positive_deviation {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (h : ∑ i ∈ s, p i * x i = 0) :
    (∑ i ∈ s, p i * |x i|) = 2 * ∑ i ∈ s, p i * max (x i) 0 := by
  rw [Finset.mul_sum]
  conv_lhs => rw [← add_zero (∑ i ∈ s, p i * |x i|), ← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rcases le_total 0 (x i) with h | h
  · rw [abs_of_nonneg h, max_eq_left h]
    ring
  · rw [abs_of_nonpos h, max_eq_right h]
    ring

theorem tail_mass {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ p i) (a L : ℝ) (ha : 0 ≤ a)
    (hL : ∀ i ∈ s, x i ≤ L) (hp : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, p i * x i) ≤ a + L * ∑ i ∈ s, if a ≤ x i then p i else 0 := by
  have eq : a = ∑ i ∈ s, p i * a := by rw [← Finset.sum_mul, hp, one_mul]
  calc
    _ ≤ ∑ i ∈ s, (p i*a + L*(if a ≤ x i then p i else 0)) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      split
      · nlinarith [mul_le_mul_of_nonneg_left (hL i hi) (h i hi), mul_nonneg (h i hi) ha]
      · next hn =>
          simpa using mul_le_mul_of_nonneg_left (le_of_not_ge hn) (h i hi)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← eq]

theorem velocity_exclusion {j d e C v : ℝ} (hj : 0 < j) (hd : 0 ≤ d)
    (he : e ≤ j/4) (hv : 8*C ≤ v) (hcost : v*d ≤ 2*j)
    (h : j ≤ j/4 + C*d + e) : False := by
  nlinarith [mul_le_mul_of_nonneg_right hv hd]

end ConditionedHistory24
end
