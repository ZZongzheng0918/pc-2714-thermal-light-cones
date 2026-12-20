open scoped BigOperators
noncomputable section
namespace Filter29

-- Normalization and the defect of the first smooth multiplier.
theorem mass_loss {ι : Type*} (s : Finset ι) (p f d : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hn : ∑ i ∈ s, p i = 1)
    (hf : ∀ i ∈ s, 1 - (f i)^2 ≤ d i) :
    1 - ∑ i ∈ s, p i*(f i)^2 ≤ ∑ i ∈ s, p i*d i := by
  rw [← hn, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i hi => by
    linarith only [mul_le_mul_of_nonneg_left (hf i hi) (hp i hi)]

theorem defect_product {r f m s d : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hm : 0 < m) (hms : s ≤ m) (hf : f ≤ s*d) (hd : 0 ≤ d)
    (h : r*m^2 ≤ 1) : r*f*s ≤ d := by
  have hsq : s^2 ≤ m^2 := by nlinarith
  have h1 : r*s^2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hsq hr) h
  calc
    r*f*s ≤ r*(s*d)*s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hr) hs
    _ = (r*s^2)*d := by ring
    _ ≤ d := by simpa using mul_le_mul_of_nonneg_right h1 hd

theorem weighted_information {x y p D : ℝ} (h : x-y ≤ D) (hy : y ≤ p) :
    x ≤ D+p := by linarith

-- Costs for the complementary register and the ensemble change.
theorem translate_index {j t : ℝ} (h : |j-t| ≤ 1/2) (hj : 1 ≤ |j|) :
    |j| ≤ 2 * |t| := by
  have hh : |j| ≤ |j-t| + |t| := by simpa using abs_add_le (j-t) t
  linarith

theorem phase_change {a b f g : ℝ} (h : |a-f| ≤ g) (k : |b-f| ≤ g) :
    |a-b| ≤ 2*g := by
  rw [abs_le] at *
  constructor <;> linarith

theorem near_cost {u n h k : ℝ} (hn : n ≤ h) (hn0 : 0 ≤ n)
    (hk : 0 ≤ k) (hu : u ≤ (k+n)*n) : u ≤ (k+h)*h := by
  exact hu.trans (mul_le_mul (by linarith) hn hn0 (by linarith))

theorem remote_cost {n k v a : ℝ} (hk : 0 ≤ k) (hn : 0 ≤ n)
    (h1 : a ≤ n) (h2 : a ≤ v) : (k+n)*a ≤ n*(k+v) := by
  linarith [mul_le_mul_of_nonneg_left h1 hk, mul_le_mul_of_nonneg_left h2 hn]

theorem window_budget {ι : Type*} (s : Finset ι) (p n c : ι → ℝ)
    (k v D : ℝ) (hk : 0 ≤ k) (hv : 0 ≤ v)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hn : ∀ i ∈ s, 0 ≤ n i)
    (hc : ∀ i ∈ s, c i ≤ n i) (hd : ∀ i ∈ s, c i ≤ v)
    (hD : ∑ i ∈ s, p i*n i ≤ D) :
    ∑ i ∈ s, p i*((k+n i)*c i) ≤ D*(k+v) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hD (add_nonneg hk hv))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (remote_cost hk (hn i hi) (hc i hi) (hd i hi)) (hp i hi)

theorem recover_signed {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (a b : ℝ) (hx : ∀ i ∈ s, |x i| ≤ b) (ha : |a - ∑ i ∈ s, w i*x i| ≤ b) :
    |a| ≤ b+(∑ i ∈ s, |w i|)*b := by
  have h : |∑ i ∈ s, w i*x i| ≤ (∑ i ∈ s, |w i|)*b := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx i hi) (abs_nonneg _)
  have z := abs_add_le (a - ∑ i ∈ s, w i*x i) (∑ i ∈ s, w i*x i)
  rw [sub_add_cancel] at z
  exact z.trans (add_le_add ha h)

theorem two_averages (j j0 j1 u v w r : ℝ) :
    j + (u-j0+r) + ((w-j1)-(v-j1)) = (j-j0)+(u-v)+w+r := by ring

theorem absorb_translate {P F G N a c e : ℝ} (h : |P-F| ≤ a*N+e)
    (k : a*N ≤ c*N) (t : F+c*N ≤ G) : P ≤ G+e := by
  linarith [(abs_le.mp h).2]

-- The finite iteration and its limiting exponents.
def step (x : ℝ) := 2*(1+x)/(4+3*x)

theorem step_identity {x : ℝ} (hx : 0 ≤ x) :
    step x = 2/(3+1/(1+x)) := by
  unfold step
  have h : 0 < 3+1/(1+x) := by positivity
  field_simp
  ring

theorem step_difference {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    step x - step y = 2*(x-y)/((4+3*x)*(4+3*y)) := by
  unfold step
  field_simp
  ring

theorem contraction {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≤ x) :
    0 ≤ step x - step y ∧ step x - step y ≤ (x-y)/8 := by
  rw [step_difference hx hy]
  have hu : 16 ≤ (4+3*x)*(4+3*y) := by nlinarith
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · apply (div_le_iff₀ (by linarith : 0 < (4+3*x)*(4+3*y))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hxy)]

theorem midpoint {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (h : step y = y) :
    (x+step x)/2 - y ≤ (9/16)*(x-y) := by
  have a := (contraction (hy.trans hxy) hy hxy).2
  rw [h] at a
  linarith

theorem fixed_point :
    step ((Real.sqrt 7-1)/3) = (Real.sqrt 7-1)/3 := by
  unfold step
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  have p := Real.sqrt_nonneg (7:ℝ)
  apply (div_eq_iff (by linarith : 4+3*((Real.sqrt 7-1)/3) ≠ 0)).mpr
  nlinarith

theorem physical_power :
    (3*((Real.sqrt 7-1)/3))/(1+3*((Real.sqrt 7-1)/3)) = 1 - 1/Real.sqrt 7 := by
  have hp : 0 < Real.sqrt 7 := by positivity
  rw [show 1+3*((Real.sqrt 7-1)/3) = Real.sqrt 7 by ring]
  field_simp


theorem sample_power : 1-1/Real.sqrt 7 < 5/8 := by
  have hp : 0 < Real.sqrt 7 := by positivity
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  have hm : Real.sqrt 7 < 8/3 := by nlinarith
  have hb : (3:ℝ)/8 < 1/Real.sqrt 7 := (lt_div_iff₀ hp).mpr (by linarith)
  linarith

theorem compact_support_cost {j a b r m : ℝ} (hj : j ≤ b) (hb : b ≤ m*r)
    (hr : r ≤ a) (hm : 0 ≤ m) : j ≤ m*a :=
  hj.trans (hb.trans (mul_le_mul_of_nonneg_left hr hm))


-- The two time intervals and the sharper transport exponent.
theorem two_times (j j0 j1 j2 t u v w x : ℝ) :
    j+(t-j0)+((u-j1)-(v-j1))+((w-j2)-(x-j2)) =
    (j-j0)+(t-v)+(u-x)+w := by ring

def exponentStep (a : ℝ) := (2-1/(1+2*a))/3

theorem sharpened_identity {a : ℝ} (ha : 1/2 ≤ a) :
    exponentStep a - 1/2 = (a-1/2)/(3*(1+2*a)) := by
  unfold exponentStep
  have h : 0 < 1+2*a := by linarith
  field_simp
  ring

theorem sharpened_contraction {a : ℝ} (ha : 1/2 ≤ a) :
    0 ≤ exponentStep a - 1/2 ∧ exponentStep a - 1/2 ≤ (a-1/2)/6 := by
  rw [sharpened_identity ha]
  have h : 6 ≤ 3*(1+2*a) := by linarith
  exact ⟨div_nonneg (sub_nonneg.mpr ha) (by linarith),
    div_le_div_of_nonneg_left (sub_nonneg.mpr ha) (by norm_num) h⟩

theorem sharpened_midpoint {a : ℝ} (ha : 1/2 ≤ a) :
    (a+exponentStep a)/2-1/2 ≤ (7/12)*(a-1/2) := by
  linarith [(sharpened_contraction ha).2]

theorem weighted_scale {a : ℝ} (ha : 1/2 ≤ a) :
    1/(1+2*a) + 2*a*(1/(1+2*a)) = 1 := by
  have h : 0 < 1+2*a := by linarith
  field_simp

theorem transport_offset {a r : ℝ} (ha : 1/2 ≤ a) (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    9/4*r < 1+a*r := by nlinarith

theorem large_slice_margin {a r v e : ℝ} (h : r+2*a*r = 1)
    (hv : 1/2+e < v) :
    1+a*r+(1-r/2+e)-(1+v) < 1-r := by linarith

theorem defect_margin {r e : ℝ} (he : 0 < e) :
    1+(1-r)-2*(1-r/2+e) < 0 := by linarith

theorem internal_margin {r v e : ℝ} (h : 2+2*e < 3*v+r) (he : 0 < e) :
    1+(1-r)-3/2*(2*v-e) < 0 := by linarith

theorem limit_physical : (3*(1/2 : ℝ))/(1+3*(1/2)) = 3/5 := by norm_num

theorem example_physical : (3:ℝ)*(51/100)/(1+3*(51/100)) < 61/100 := by norm_num

end Filter29
end
