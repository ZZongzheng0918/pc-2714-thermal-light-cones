noncomputable section
namespace Swap34

-- Averages, edge losses and the powers in the local gain argument.
theorem cut_sandwich {D F x y r : ℝ} (hD : D ≤ F) (hF : F ≤ D+r)
    (hx : x ≤ D) (hy : F ≤ y) : x ≤ y ∧ F-x ≤ D-x+r := by
  constructor <;> linarith

theorem sum_of_averages {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (d : ι → κ → ℝ) (n : ℝ) (h : ∀ k ∈ t, ∑ i ∈ s, d i k ≤ n) :
    ∑ i ∈ s, ∑ k ∈ t, d i k ≤ (t.card : ℝ)*n := by
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum h

theorem restart {u r n b : ℝ} (hr : 1 ≤ r) (hu : 0 ≤ u) :
    u*(1+r*n*b) ≤ u*r*(1+n*b) := by
  nlinarith [mul_le_mul_of_nonneg_left hr hu]

theorem low_window {x y m a : ℝ} (h : x ≤ y) (ha : 1/2 ≤ a) :
    m-a*(y-x)-x/2 ≤ m-y/2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]

theorem fixed_sign {a : ℝ} (ha : 0 < a) :
    (1+3*a)/(5+7*a) < a ↔ 1 < 7*a^2+2*a := by
  rw [div_lt_iff₀ (by positivity : 0 < 5+7*a)]
  constructor <;> intro h <;> nlinarith

theorem fixed_root : 7*((2*Real.sqrt 2-1)/7)^2+2*((2*Real.sqrt 2-1)/7)=1 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem reciprocal_root : ((2*Real.sqrt 2-1)/7)*(1+2*Real.sqrt 2)=1 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem physical_root : (2:ℝ)/(3+(1+2*Real.sqrt 2)) = 1-Real.sqrt 2/2 := by
  rw [div_eq_iff (by positivity : (3:ℝ)+(1+2*Real.sqrt 2) ≠ 0)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem gap_identity {a v : ℝ} (ha : 0 < a) :
    (1+3*v)/2 - (2-2*v-(1-v)/(1+a)) =
      ((5+7*a)*v-(1+3*a))/(2*(1+a)) := by
  have h : 1+a ≠ 0 := by positivity
  field_simp
  ring

theorem gap_positive {a v : ℝ} (ha : 0 < a) (hv : (1+3*a)/(5+7*a) < v) :
    2-2*v-(1-v)/(1+a) < (1+3*v)/2 := by
  rw [← sub_pos, gap_identity ha]
  rw [div_lt_iff₀ (by positivity : 0 < 5+7*a)] at hv
  exact div_pos (by linarith) (by positivity)

theorem map_difference {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1+3*a)/(5+7*a)-(1+3*b)/(5+7*b)=8*(a-b)/((5+7*a)*(5+7*b)) := by
  have h : 5+7*a ≠ 0 := by positivity
  have k : 5+7*b ≠ 0 := by positivity
  field_simp
  ring

theorem delay_margin {d m b : ℝ} (h : d < (m+b)/2) :
    2*d-b < m := by linarith

theorem localization {v : ℝ} (hv : 261/1000 < v) :
    86/100+(80:ℝ)/200 < 1+v ∧ (52:ℝ)/200 < v := by
  constructor <;> linarith

theorem short_gain {a v : ℝ} (ha : a ≤ 273/1000) (hv : 261/1000 < v) :
    86/100+35/100*a+80/100-(1+v) < 52/100 := by linarith

-- Exchange against an independent centered reference and the signed budgets.
theorem swap_scalar (x y : ℝ) : (x-y)^2 = x^2+y^2-2*x*y := by ring

theorem swap_expectation {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (p : ι → ℝ) (q : κ → ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (hp : ∑ i ∈ s, p i = 1) (hq : ∑ k ∈ t, q k = 1)
    (hy : ∑ k ∈ t, q k * y k = 0) :
    ∑ i ∈ s, p i * ∑ k ∈ t, q k * (x i - y k)^2 =
     (∑ i ∈ s, p i * (x i)^2) + ∑ k ∈ t, q k * (y k)^2 := by
  have he (i : ι) :
      ∑ k ∈ t, q k * (x i - y k)^2 = (x i)^2 + ∑ k ∈ t, q k * (y k)^2 := by
    calc
      _ = ∑ k ∈ t, (q k * (x i)^2 + q k * (y k)^2 - 2*x i*(q k*y k)) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, hq, hy]
        ring
  simp_rw [he, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]

theorem branch_exact (p x y a : ℝ) :
    x-a = (p*x+(1-p)*y-a)+(1-p)*(x-y) := by ring

theorem kinetic_sum (g k v a b : ℝ) (h : g+k = v) (hv : v ≤ a) (hb : 0 ≤ b) :
    g ≤ a+b-k := by linarith

theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i+1)-f i) = f n - f 0 := by
  exact Finset.sum_range_sub f n

theorem coarse_charge {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {u t d : ℝ} (ht : 0 < t) (hd : 0 < d)
    (h : ∑ i ∈ s, x i ≤ u*t*d) :
    (∑ i ∈ s, x i)/(t*d) ≤ u := by
  rw [div_le_iff₀ (by positivity : 0 < t*d)]
  linarith

theorem fragment {r d : ℝ} (hr : 0 ≤ r) (h : r ≤ d) : r^3 ≤ d^2*r := by
  calc
    r^3 = r^2*r := by ring
    _ ≤ d^2*r := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h 2) hr

theorem absolute_cap {x a b c : ℝ} (ha : x ≤ a) (hb : x ≤ b)
    (hc : b ≤ c) : x ≤ min a c := le_min ha (hb.trans hc)

theorem mesh_power {t e : ℝ} : (t^3*e^3)^2 = (t^3)^2 * (e^2)^3 := by ring

theorem mark_limit {x d t a : ℝ} (hd : d ≤ a*t) (hx : x ≤ d) :
    x ≤ a*t := hx.trans hd

theorem descend {d e t r z : ℝ} (h : 0 ≤ t) (hr : 0 ≤ r)
    (hz : 0 ≤ z) (he : e ≤ d-t-r-z) : e ≤ d := by linarith

theorem closure {r b g a : ℝ} (h : r ≤ b+g) (hb : b ≤ a/4)
    (hg : g ≤ a/4) : 2*r ≤ a := by linarith

theorem constructor_power : (2:ℝ)^12 > (21/20:ℝ)^144 := by norm_num

theorem error_product {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/256) :
    256*x^12 ≤ x^9 := by
  have h1 : x^3 ≤ x := by
    nlinarith [mul_nonneg hx (show 0 ≤ 1-x^2 by nlinarith)]
  calc
    256*x^12 = (256*x^3)*x^9 := by ring
    _ ≤ 1*x^9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end Swap34
end
