import Mathlib

/- Auxiliary propagation lemmas for PC-2714. No spin-chain hypothesis is encoded here. -/
noncomputable section
namespace ThermalCut
open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Op" => E →L[ℂ] E

/-- Midpoint splitting with no inclusion assumption between the two interior projections.
 A and B stand for the input and output maps, U and V for consecutive steps. -/
theorem split (A B U V P Q : Op)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1)
    :
    ‖B * V * U * A‖ ≤ ‖B * V * P‖ + ‖(1 - Q) * U * A‖ +
      ‖B * V * Q‖ * ‖(1 - P) * U * A‖ + ‖(1 - Q) * P‖ := by
  let D := 1 - Q
  have contract : ∀ X Y : Op, ‖Y‖ ≤ 1 → ‖X * Y‖ ≤ ‖X‖ :=
    fun X Y h => (norm_mul_le X Y).trans (mul_le_of_le_one_right (norm_nonneg _) h)
  have contract' : ∀ X Y : Op, ‖X‖ ≤ 1 → ‖X * Y‖ ≤ ‖Y‖ :=
    fun X Y h => (norm_mul_le X Y).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  have idn :
      B * V * U * A =
        B * V * P * (U * A) + B * V * (D * U * A) +
        B * V * Q * ((1 - P) * U * A) - B * V * (D * P) * (U * A) := by
    unfold D
    noncomm_ring
  have hua : ‖U * A‖ ≤ 1 := (contract U A ha).trans hu
  have hbv : ‖B * V‖ ≤ 1 := (contract B V hv).trans hb
  rw [idn]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((contract _ _ hua).trans (contract' _ _ hbv)))
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
  exact (norm_add_le _ _).trans (add_le_add (contract _ _ hua) (contract' _ _ hbv))

theorem scalar_step {x y z b w g h : ℝ}
    (hz : 0 ≤ z) (hx : x ≤ b * z) (hy0 : 0 ≤ y)
    (hy : y ≤ g * z) (hb : 2 * b + h + g^2 * z ≤ w) :
    2 * x + y^2 + h * z ≤ w * z := by
  have hy2 : y^2 ≤ (g*z)^2 := pow_le_pow_left₀ hy0 hy _
  nlinarith [mul_le_mul_of_nonneg_right hb hz]

#print axioms split
#print axioms scalar_step

/-- An abstract induction for the transfer estimate. The envelope F has the normalized
 initial tail and scales by b, g at the two cuts. The slack is paid only beyond R. -/
theorem propagate
    (e : ℕ → ℝ → ℝ) (R : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (gap : ℝ → ℝ)
    (θ b g h w : ℝ) (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hn : ∀ j d, 0 ≤ e j d) (hr : ∀ j, 0 ≤ R j) (hr0 : R 0 = 0)
    (hr2 : ∀ j, 2 * R j < R (j+1))
    (h0 : ∀ d, 0 < d → e 0 d ≤ F 0 d)
    (recurrence : ∀ j d q, 0 < q → 2*q < d →
      e (j+1) d ≤ 2 * e j (d-q) + (e j q)^2 + gap (d-2*q))
    (scales : ∀ j D, R (j+1) - 2 * R j < D →
      0 ≤ F j D ∧
      F j ((1-θ)*D) ≤ b * F j D ∧
      F j (θ*D) ≤ g * F j D ∧
      gap ((1-2*θ)*D) ≤ h * F j D ∧
      2*b+h+g^2*F j D ≤ w ∧
      w * F j D ≤ F (j+1) (D - (R (j+1) - 2*R j))) :
    ∀ j d, R j < d → e j d ≤ F j (d - R j) := by
  intro j
  induction j with
  | zero =>
    intro d hd
    rw [hr0, sub_zero]
    exact h0 d (by simpa [hr0] using hd)
  | succ j ih =>
    intro d hd
    let D := d - 2 * R j
    let q := R j + θ * D
    have hD : 0 < D := by dsimp [D]; linarith [hr2 j]
    have hq : 0 < q := by dsimp [q]; exact add_pos_of_nonneg_of_pos (hr j) (mul_pos hθ hD)
    have hshort : 2 * q < d := by
      have ht := mul_lt_mul_of_pos_right hθ' hD
      dsimp [q,D] at *
      linarith
    have hleft : R j < q := by dsimp [q]; linarith [mul_pos hθ hD]
    obtain ⟨hz,hb,hg,hgap,hbudget,hnxt⟩ := scales j D (by dsimp [D]; linarith)
    have h1 := ih (d-q) (by linarith)
    have h2 := ih q hleft
    rw [show d-q-R j = (1-θ)*D by dsimp [q,D]; ring] at h1
    rw [show q-R j = θ*D by dsimp [q]; ring] at h2
    have h3 := recurrence j d q hq hshort
    rw [show d-2*q = (1-2*θ)*D by dsimp [q,D]; ring] at h3
    rw [show D - (R (j+1) - 2*R j) = d-R (j+1) by dsimp [D]; ring] at hnxt
    exact h3.trans ((add_le_add_right hgap _).trans
      ((scalar_step hz (h1.trans hb) (hn j q) (h2.trans hg) hbudget).trans hnxt))

#print axioms propagate

/-- Explicit power profile in the transfer argument. -/
def profile (M w s : ℝ) (j : ℕ) (D : ℝ) : ℝ := M * (w ^ j / D) ^ s

/-- Instantiation of propagate. The numerical slack and the initial physical estimate
    are hypotheses. All intermediate profile comparisons are proved. -/
theorem power_transfer (e : ℕ → ℝ → ℝ) (R : ℕ → ℝ)
    (M C w s θ a η : ℝ)
    (hc : 0 ≤ C) (hm : C ≤ M) (hw : 1 ≤ w) (hs : 0 ≤ s)
    (hθ : 0 < θ) (hθ' : θ < 1/2) (ha : 0 < a)
    (he : 0 ≤ η)
    (hcη : (1/(1-2*θ))^s * C ≤ η * M)
    (haη : ((1/θ)^s)^2 * (M * (1/a)^s) ≤ η)
    (hwη : 2*(1/(1-θ))^s + 2*η ≤ w^s)
    (hn : ∀ j d, 0 ≤ e j d)
    (hr0 : R 0 = 0) (hr : ∀ j, R (j+1) = 2*R j + a*w^j)
    (h0 : ∀ d, 0 < d → e 0 d ≤ C * (1/d)^s)
    (recurrence : ∀ j d q, 0 < q → 2*q < d →
      e (j+1) d ≤ 2 * e j (d-q) + (e j q)^2 + C * (1/(d-2*q))^s) :
    ∀ j d, R j < d → e j d ≤ profile M w s j (d - R j) := by
  have hm0 : 0 ≤ M := hc.trans hm
  have hw0 : 0 < w := by linarith
  have hrp : ∀ j, 0 ≤ R j := by
    intro j
    induction j with
    | zero => rw [hr0]
    | succ j ih => rw [hr]; positivity
  have hr2 : ∀ j, 2 * R j < R (j+1) := by
    intro j
    rw [hr]
    exact lt_add_of_pos_right _ (by positivity)
  apply propagate e R (profile M w s) (fun d => C * (1/d)^s)
    θ ((1/(1-θ))^s) ((1/θ)^s) η (w^s) hθ hθ' hn hrp hr0 hr2 _ recurrence
  · intro j D hD
    rw [hr] at hD
    have hwj : 0 < w^j := by positivity
    have hd : a*w^j < D := by linarith
    have hd0 : 0 < D := lt_trans (by positivity) hd
    have hscale (k : ℝ) (hk : 0 < k) :
        profile M w s j (k*D) = (1/k)^s * profile M w s j D := by
      unfold profile
      rw [show w^j / (k*D) = 1/k * (w^j/D) by field_simp,
        Real.mul_rpow (by positivity) (by positivity)]
      ring
    have cap : profile M w s j D ≤ M * (1/a)^s := by
      apply mul_le_mul_of_nonneg_left _ hm0
      apply Real.rpow_le_rpow (by positivity) _ hs
      rw [div_le_div_iff₀ hd0 ha]
      linarith
    refine ⟨?_,(hscale _ (by linarith : 0 < 1-θ)).le,(hscale _ hθ).le,?_,?_,?_⟩
    · unfold profile
      positivity
    · have ht : 0 < 1-2*θ := by linarith
      have hl : (1/D)^s ≤ (w^j/D)^s :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (one_le_pow₀ hw) hd0.le) hs
      change C * (1/((1-2*θ)*D))^s ≤ η * (M * (w^j/D)^s)
      rw [show 1/((1-2*θ)*D) = 1/(1-2*θ) * (1/D) by field_simp,
        Real.mul_rpow (by positivity) (by positivity)]
      calc
        _ = (1/(1-2*θ))^s * C * (1/D)^s := by ring
        _ ≤ η * M * (w^j/D)^s :=
          mul_le_mul hcη hl (by positivity) (by positivity)
        _ = _ := by ring
    · have hz := (mul_le_mul_of_nonneg_left cap (sq_nonneg ((1/θ)^s))).trans haη
      linarith
    · have hd' : 0 < D - (R (j+1) - 2*R j) := by rw [hr]; linarith
      unfold profile
      rw [pow_succ, mul_left_comm, ← Real.mul_rpow hw0.le (by positivity)]
      apply mul_le_mul_of_nonneg_left _ hm0
      apply Real.rpow_le_rpow (by positivity) _ hs
      rw [← mul_div_assoc, mul_comm w]
      exact div_le_div_of_nonneg_left (by positivity) hd' (by linarith [hr2 j])
  · intro d hd
    unfold profile
    rw [pow_zero]
    exact (h0 d hd).trans (mul_le_mul_of_nonneg_right hm (by positivity))

theorem radius_identity (R : ℕ → ℝ) (a w : ℝ)
    (h0 : R 0 = 0) (hr : ∀ j, R (j+1) = 2*R j + a*w^j) (j : ℕ) :
    (2-w)*R j = a*(2^j-w^j) := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    rw [hr, pow_succ, pow_succ]
    linear_combination 2 * ih

#print axioms power_transfer
#print axioms radius_identity

end ThermalCut
