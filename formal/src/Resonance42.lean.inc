noncomputable section
namespace Resonance42

theorem averaged_boundary {A : Type*} [AddCommGroup A] (F : ℕ → A) (n : ℕ) :
    (∑ i ∈ Finset.range n, (F (i+1) - F i)) = F n - F 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; abel

theorem two_time {A : Type*} [Ring A] (u v x k : A)
    (h : v*u=1) : v*(u*k*v-k)*u*x = (k-v*k*u)*x := by
  have g : v*(u*k*v)*u = k := by
    calc
      _ = (v*u)*k*(v*u) := by noncomm_ring
      _ = k := by rw [h, one_mul, mul_one]
  rw [mul_sub, sub_mul, g]

theorem input_exchange {A : Type*} [Ring A] (u x p e : A) :
    e*p*u*x - e*u*p*x = e*(p*u-u*p)*x := by noncomm_ring

theorem spare_cut {A : Type*} [Ring A] (p q e x : A) :
    e*(1-p)*x = e*q*(1-p)*x + e*(1-q)*(1-p)*x := by noncomm_ring

theorem commutator_split {A : Type*} [Ring A] (x y p : A) :
    x*y*p-p*x*y = x*(y*p-p*y)+(x*p-p*x)*y := by noncomm_ring

theorem balance_square (x y q : ℝ) :
    (x-q*y)^2 = x^2+q^2*y^2-2*q*(x*y) := by ring

theorem signed_gram (x y q : ℝ) :
    (x-q*y)^2 ≤ (1+q^2)*(x^2+y^2) := by
  nlinarith [sq_nonneg (q*x+y)]

theorem signed_energy (x y q : ℝ) :
    (x-q*y)^2 ≤ 2*(x^2+q^2*y^2) := by
  nlinarith [sq_nonneg (x+q*y)]

theorem vanished_branch {x y q : ℝ} (h : x=q*y) :
    x^2+q^2*y^2-2*q*(x*y)=0 := by rw [← balance_square, h, sub_self]; norm_num

theorem signed_disintegration {ι : Type*} (s : Finset ι) (x y q w : ι → ℝ) :
    (∑ i ∈ s, w i * (x i - q i * y i)^2) =
      (∑ i ∈ s, w i * (x i)^2) + (∑ i ∈ s, w i * (q i)^2 * (y i)^2)
        - ∑ i ∈ s, 2*w i*q i*x i*y i := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem light_intervals {ι : Type*} (s : Finset ι) (m f : ι → ℝ) (r : ℝ)
    (h : ∀ i ∈ s, m i ≤ r) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, m i * f i) ≤ r * ∑ i ∈ s, f i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h i hi) (hf i hi)

theorem heavy_count {ι : Type*} (s : Finset ι) (m : ι → ℝ) {r b : ℝ}
    (h : ∀ i ∈ s, r ≤ m i) (hb : ∑ i ∈ s, m i ≤ b) :
    (s.card : ℝ) * r ≤ b := by
  calc
    _ = ∑ _ ∈ s, r := by simp
    _ ≤ ∑ i ∈ s, m i := Finset.sum_le_sum h
    _ ≤ b := hb

theorem sign_flip {A : Type*} [Ring A] (h b : A) :
    h*(h*b-b*h)-(h*b-b*h)*h = h^2*b-2*h*b*h+b*h^2 := by noncomm_ring

theorem derivation_bracket {A : Type*} [Ring A] (h b a : A) :
    h*(b*a-a*b)-(b*a-a*b)*h - (b*(h*a-a*h)-(h*a-a*h)*b) =
    (h*b-b*h)*a-a*(h*b-b*h) := by noncomm_ring

theorem root_survives {x c : ℝ} {n : ℕ} (hx : x ≠ 0) (hc : c ≠ 0) :
    x*c^n ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hc)

theorem positive_moment {ι : Type*} (s : Finset ι) (m f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ m i) :
    0 ≤ ∑ i ∈ s, m i * (f i)^2 :=
  Finset.sum_nonneg fun i hi => mul_nonneg (h i hi) (sq_nonneg _)

theorem geometric_charge {a b x y : ℝ} (h : 0 ≤ a) (g : b ≤ x)
    (k : a*x ≤ y) : a*b ≤ y := (mul_le_mul_of_nonneg_left g h).trans k

theorem positive_sum_witness {ι : Type*} (s : Finset ι) (m : ι → ℝ)
    (h : 0 < ∑ i ∈ s, m i) : ∃ i ∈ s, 0 < m i := by
  by_contra! hx
  exact (not_le.mpr h) (Finset.sum_nonpos hx)

end Resonance42
end
