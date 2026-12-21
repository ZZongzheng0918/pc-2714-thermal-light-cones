import Mathlib

/- Algebraic parts of the oriented displacement argument in research note 45.
   No asymptotic input or registered challenge statement is asserted here. -/

noncomputable section
namespace Outgoing45

theorem displacement {ι : Type*} (s : Finset ι) (x : ι → ℝ) (m : ι → ι → ℝ) :
    (∑ j ∈ s, x j * ∑ i ∈ s, m j i) - (∑ i ∈ s, x i * ∑ j ∈ s, m j i)
    = ∑ j ∈ s, ∑ i ∈ s, (x j-x i)*m j i := by
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

theorem oriented {a b c d : ℝ} (he : d = a + b - c) (k : ℝ) :
    d = a + ((b-k) - c) + k := by rw [he]; ring

theorem backward_adjoint {A : Type*} [Ring A] [StarRing A]
    (D E U : A) (hd : star D = D) (he : star E = E) :
    star (D * star U * E) = E * U * D := by
  simp only [star_mul, star_star, hd, he, mul_assoc]

theorem commutator_pair {A : Type*} [Ring A] (B Q U : A) (n : ℕ) :
    (n : A) * Q * U - Q * U * B =
      ((n : A) * Q - Q*B) * U + Q * (B * U - U * B) := by
  noncomm_ring

theorem prefix_defect {A : Type*} [Ring A] (P Q : A) :
    (P-Q) - P*(1-Q) = -(1-P)*Q := by noncomm_ring

theorem signed_mass (x y a : ℝ) :
    x-a*y = ((1+a)*(x-y)+(1-a)*(x+y))/2 := by ring

theorem spectral_projection {b δ h : ℝ} (hd : 0 < δ) (hb : 0 ≤ b)
    (hm : δ^2*h^2 ≤ b^2) : h ≤ b/δ := by
  rw [le_div_iff₀ hd]
  have e : (h*δ)^2 ≤ b^2 := by rw [mul_pow, mul_comm]; exact hm
  nlinarith

theorem cold_mass {δ e h c : ℝ} (he : e ≤ δ^2*c^2)
    (ha : 0 ≤ δ) (hb : 0 ≤ c) (hm : h^2 ≤ e) : h ≤ δ*c := by
  have hs : h^2 ≤ (δ*c)^2 := by rw [mul_pow]; exact le_trans hm he
  nlinarith [mul_nonneg ha hb]

theorem split_error {a b c d k : ℝ} (ha : |a-b| ≤ k)
    (hc : |c-d| ≤ k) : |(a-c)-(b-d)| ≤ 2*k := by
  rw [show (a-c)-(b-d) = (a-b)-(c-d) by ring]
  exact (abs_sub _ _).trans (by linarith)

theorem large_direction {a b c v : ℝ} (ha : a ≤ c) (hv : c+2*v ≤ a+b) :
    2*v ≤ b := by linarith

theorem witness {a b v : ℝ} (h : 2*v ≤ a-b) : v ≤ a ∨ v ≤ -b := by
  by_contra! hn
  linarith

theorem normalize {b h c v : ℝ} (hv : 0 < v) (hb : v ≤ b)
    (hc : 0 ≤ c) (he : b*h ≤ c) : h ≤ c/v := by
  rw [le_div_iff₀ hv]
  by_cases hh : 0 ≤ h
  · exact (mul_le_mul_of_nonneg_left hb hh).trans (by linarith)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hh) hv.le).trans hc

theorem weighted_square {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (C : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hx : ∀ i ∈ s, |x i| ≤ C) :
    (∑ i ∈ s, p i * x i ^ 2) ≤ (∑ i ∈ s, p i)*C^2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i hi)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x i)) (hx i hi) 2

theorem time_telescope (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (f (i+1)-f i)) = f m - f 0 :=
  Finset.sum_range_sub f m


theorem phase_align (z : ℂ) : ∃ a : ℂ, ‖a‖ ≤ 1 ∧ a*z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨0, by simp, by simp [hz]⟩
  refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ hz⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

theorem absolute_sum {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (K : ℝ) (h : ∀ a : ι → ℂ, (∀ i, ‖a i‖ ≤ 1) → ‖∑ i ∈ s, a i*z i‖ ≤ K) :
    ∑ i ∈ s, ‖z i‖ ≤ K := by
  choose a ha hb using fun i => phase_align (z i)
  have hx := h a ha
  simp_rw [hb] at hx
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hx
  exact hx

theorem polar {ρ p v y e r : ℝ} (hρ : 0 < ρ) (hp : 0 ≤ p)
    (hv : ρ * v ≤ e * p) (he : e = y^2/4-r^2) :
    v ≤ y^2 * p / (4*ρ) := by
  rw [le_div_iff₀ (by positivity : 0 < 4*ρ)]
  have hm := mul_le_mul_of_nonneg_right (show e ≤ y^2/4 by nlinarith) hp
  linarith

theorem shift_range {u s τ : ℝ} (hs : |s| ≤ τ) (hu : |u| ≤ τ) :
    |s-u| ≤ 2*τ := (abs_sub _ _).trans (by linarith)

end Outgoing45
end

#print axioms Outgoing45.displacement
#print axioms Outgoing45.oriented
#print axioms Outgoing45.backward_adjoint
#print axioms Outgoing45.commutator_pair
#print axioms Outgoing45.prefix_defect
#print axioms Outgoing45.signed_mass
#print axioms Outgoing45.spectral_projection
#print axioms Outgoing45.cold_mass
#print axioms Outgoing45.split_error
#print axioms Outgoing45.large_direction
#print axioms Outgoing45.witness
#print axioms Outgoing45.normalize
#print axioms Outgoing45.weighted_square
#print axioms Outgoing45.time_telescope
#print axioms Outgoing45.phase_align
#print axioms Outgoing45.absolute_sum
#print axioms Outgoing45.polar
#print axioms Outgoing45.shift_range
