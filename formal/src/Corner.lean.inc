open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

theorem influence13 {ι : Type*} (s : Finset ι) (p a b f : ι → ℝ)
    (e : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s, p i = 1)
    (ha : ∀ i ∈ s, 0 ≤ a i - f i ∧ a i - f i ≤ e)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ e) :
    |(∑ i ∈ s, p i * (a i - b i)) - ∑ i ∈ s, p i * f i| ≤ e := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, p i * e := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_sub,abs_mul, abs_of_nonneg (hp i hi)]
      refine mul_le_mul_of_nonneg_left ?_ (hp i hi)
      obtain ⟨h1,h2⟩ := ha i hi
      obtain ⟨h3,h4⟩ := hb i hi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = e := by rw [← Finset.sum_mul,ht,one_mul]

theorem layer13 (x q z e : ℝ) (hx : 0 ≤ x - q*z)
    (hh : x - q*z ≤ e) : |(z - x) - (1-q)*z| ≤ e := by
  rw [show z - x - (1-q)*z = -(x-q*z) by ring, abs_neg, abs_of_nonneg hx]
  exact hh

theorem gap_corner13 (u v S r : ℝ)
    (h : S*r ≤ u+v) : S*r/2 ≤ u ∨ S*r/2 ≤ v := by
  by_contra! bad
  linarith

theorem stationary_gate13 (D G A : SpinMatrix n d) :
    G*A*D - G*D*A - (A*G*D - G*D*A) = (G*A - A*G)*D := by
  noncomm_ring

def kick13 (B Y : SpinMatrix n d) :=
  Bᴴ * Y * B - (2:ℂ)⁻¹ • ((Bᴴ * B) * Y + Y * (Bᴴ * B))

theorem kick_comm13 (B Y : SpinMatrix n d) :
    (2:ℂ) • kick13 B Y =
     Bᴴ * (Y * B - B * Y) + (Bᴴ * Y - Y * Bᴴ) * B := by
  unfold kick13
  rw [smul_sub, smul_smul, mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul,
    show (2:ℂ) = 1+1 by norm_num,add_smul,one_smul]
  noncomm_ring

end SpinCut
end
