open scoped BigOperators
noncomputable section
namespace Shell27

-- Diagonal matrix elements on one momentum sector are invariant.
theorem cyclic_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (a : ℝ)
    (h : ∀ j ∈ s, f j = a) : ∑ j ∈ s, f j = s.card * a := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

-- Multiplicity after forming the sum of energy windows.
theorem window_count {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (p : ι → ℝ) (u : κ → ι → ℝ) (c : ℝ)
    (h : ∀ i ∈ s, ∑ j ∈ t, u j i = c) :
    ∑ j ∈ t, ∑ i ∈ s, p i * u j i = c * ∑ i ∈ s, p i := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum, h i hi, mul_comm]

theorem rounding {a b : ℝ} (ha : 1 ≤ a) (hb : b ≤ a + 1) : b ≤ 2*a := by
  linarith

theorem register_cost {s t E e w β a z M : ℝ}
    (h₁ : s ≤ t + β*(E+w-e)+M)
    (h₂ : β*E + z - β*w ≤ a) :
    s - a ≤ t - β*e - z + 2*β*w + M := by linarith

theorem embedding_cost {s t E e w β a z M : ℝ}
    (h₁ : t + β*(E-w-e) ≤ s)
    (h₂ : a ≤ β*E + z + β*w + M) :
    a - s ≤ -t + β*e + z + 2*β*w + M := by linarith

theorem conjugation_pair {x y x₀ slope b : ℝ}
    (hp : |x-x₀-slope| ≤ b) (hm : |y-x₀+slope| ≤ b) :
    |(x+y)/2-x₀| ≤ b := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hp
  obtain ⟨h₃,h₄⟩ := abs_le.mp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem shell_variational {avg loss D a lam E ε : ℝ} (hl : 0 ≤ lam)
    (h₁ : E - ε ≤ avg) (h₂ : loss ≤ D + a) :
    lam*E-D ≤ (lam*avg-loss)+a+lam*ε := by
  linarith [mul_le_mul_of_nonneg_left h₁ hl]

theorem shifted_power {x k : ℝ} (hk : 0 < k)
    (h : x/k - (x/k)^2 ≤ Real.log (1+x/k)) :
    x - x^2/k ≤ k * Real.log (1+x/k) := by
  have hh := mul_le_mul_of_nonneg_left h hk.le
  convert hh using 1
  field_simp

theorem upper_tail {ι : Type*} (s t : Finset ι) (h : s ⊆ t)
    (x : ι → ℝ) (a : ℝ) (hu : ∀ i ∈ s, a ≤ x i) :
    s.card * Real.exp a ≤ ∑ i ∈ t, Real.exp (x i) := by
  calc
    _ = ∑ _i ∈ s, Real.exp a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, Real.exp (x i) :=
      Finset.sum_le_sum fun i hi => Real.exp_le_exp.mpr (hu i hi)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => (Real.exp_pos _).le

theorem tail_from_loss {ι : Type*} (s : Finset ι) (u : ι → ℝ) (q M : ℝ)
    (h₁ : ∀ i ∈ s, q ≤ u i) (h₂ : ∑ i ∈ s, u i ≤ M) :
    s.card*q ≤ M := by
  calc
    _ = ∑ _j ∈ s, q := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := (Finset.sum_le_sum h₁).trans h₂

theorem overlap_linear {x b c p a : ℝ} (hc : 0 < c)
    (h₀ : a ≤ x) (h : x ≤ b + c*p) (hb : 2*b ≤ a) :
    a/(2*c) ≤ p := by
  apply (div_le_iff₀ (by positivity : 0 < 2*c)).mpr
  linarith

theorem dense_test {ι : Type*} (s : Finset ι) (cost gain : ι → ℝ)
    (a b : ℝ) (h : ∀ i ∈ s, a - cost i ≤ gain i)
    (hc : ∑ i ∈ s, cost i ≤ b) :
    s.card*a - b ≤ ∑ i ∈ s, gain i := by
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hh
  linarith

theorem fine_margin {j v lam E D m : ℝ} (hl : 0 < lam)
    (hE : j*m ≤ E) (hD : D ≤ v*j*m) :
    (lam-v)*j*m ≤ lam*E-D := by
  linarith [mul_le_mul_of_nonneg_left hE hl.le]

theorem tilt_atom {p t a c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (hp : c ≤ p)
    (h : p*Real.exp t ≤ a) : c*Real.exp t ≤ a ∧ c ≤ a := by
  have hs := mul_le_mul_of_nonneg_right hp (Real.exp_pos t).le
  refine ⟨hs.trans h, ?_⟩
  have he : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
  nlinarith

theorem entropy_prices {a b c x y : ℝ} (hx : a ≤ x) (hy : y ≤ b)
    (h : x-y ≤ c) : a-b ≤ c := by linarith


-- Absorb the finite-size term after choosing the interval width.
theorem fourth_power_cost {a u b c : ℝ} (h : a^4 ≤ u + b + c)
    (hb : 4*b ≤ a^4) (hc : 4*c ≤ a^4) : a^4 ≤ 2*u := by
  linarith

-- Young's inequality at conjugate powers 4 and 4/3.
theorem quartic_young (x y : ℝ) :
    4*x*y^3 ≤ x^4 + 3*y^4 := by
  have h : 0 ≤ (x-y)^2 * ((x+y)^2 + 2*y^2) := by positivity
  linarith only [h]

theorem sparse_event {p cost t Z : ℝ}
    (hp : Real.exp (-cost) ≤ p) (hz : p * Real.exp t ≤ Z) :
    Real.exp (t-cost) ≤ Z := by
  rw [show t-cost = -cost+t by ring, Real.exp_add]
  exact (mul_le_mul_of_nonneg_right hp (Real.exp_pos t).le).trans hz

-- The distance envelope of a kept interval has a summable square.
theorem distance_term (x : ℝ) (h : 1 ≤ x) :
    1/x^2 ≤ 2/x - 2/(x+1) := by
  have hx : 0 < x := by linarith
  field_simp
  linarith

theorem distance_tail (b : ℝ) (hb : 1 ≤ b) (m : ℕ) :
    (∑ j ∈ Finset.range m, 1/(b+(j:ℝ))^2) ≤ 2/b - 2/(b+(m:ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    have hp : 0 ≤ (m:ℝ) := by positivity
    have ht := distance_term (b+(m:ℝ)) (by linarith)
    linarith only [ih, ht]

-- A rejected center at distance d is charged to a no larger radius b.
theorem distance_charge (b B d h K : ℝ) (hb : 0 < b) (hd : 0 ≤ d)
    (hs : b ≤ B) (ht : d ≤ 2*B) (hh : 0 ≤ h) (hk : h*B ≤ K) :
    h^2 ≤ (3*K/(b+d))^2 := by
  have h1 : h ≤ 3*K/(b+d) := by
    apply (le_div_iff₀ (by positivity : 0 < b+d)).mpr
    linarith [mul_le_mul_of_nonneg_left hs hh, mul_le_mul_of_nonneg_left ht hh]
  exact pow_le_pow_left₀ hh h1 2

-- The column cost includes the per-interval subtraction before summing.
theorem packed_charge {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (h : ι → ℝ) (w : ι → κ → ℝ) (D : κ → ℝ) (A C total : ℝ)
    (hc : 0 ≤ C) (hr : ∀ i ∈ s, (h i)^2 ≤ ∑ j ∈ t, w i j)
    (hw : ∀ j ∈ t, ∑ i ∈ s, w i j ≤ C*(D j-A))
    (hd : ∑ j ∈ t, D j ≤ total + t.card*A) :
    ∑ i ∈ s, (h i)^2 ≤ C*total := by
  have h₁ := Finset.sum_le_sum hr
  rw [Finset.sum_comm] at h₁
  have h₂ := Finset.sum_le_sum hw
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h₂
  exact (h₁.trans h₂).trans (mul_le_mul_of_nonneg_left (by linarith) hc)

theorem reverse_echo {u v x y h k : ℝ}
    (h₀ : x-y ≤ h) (h₁ : y ≤ v+k) (h₂ : u ≤ x+k) :
    u-v ≤ h+2*k := by linarith

theorem quadratic_pressure {ι : Type*} (s : Finset ι) (lam h : ι → ℝ)
    (D : ℝ) (hd : ∑ i ∈ s, (h i)^2 ≤ D) :
    (∑ i ∈ s, 2*lam i*h i) - D ≤ ∑ i ∈ s, (lam i)^2 := by
  have ht : ∀ i ∈ s, 2*lam i*h i ≤ (lam i)^2 + (h i)^2 := by
    intro i _
    linarith [sq_nonneg (lam i-h i)]
  have hh := Finset.sum_le_sum ht
  rw [Finset.sum_add_distrib] at hh
  linarith

end Shell27
end
