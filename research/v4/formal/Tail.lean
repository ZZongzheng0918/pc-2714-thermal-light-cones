import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Convert
set_option maxHeartbeats 500000

/- Analytic transfer for a variable error tail. This file does not postulate or prove
   the Hamiltonian estimates. The abstract recurrence and tail are explicit inputs. -/
noncomputable section
namespace AdaptiveCut

def Z (h : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ := 2^j * h x
def coeff (j : ℕ) : ℝ := 3 - 2 / 2^j

theorem coeff_step (j : ℕ) : coeff (j+1) = coeff j + 1 / 2^j := by
  unfold coeff
  rw [pow_succ]
  field_simp
  ring

theorem coeff_bounds (j : ℕ) : 1 ≤ coeff j ∧ coeff j ≤ 3 := by
  have ht : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hu : (2:ℝ) / 2^j ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold coeff
  constructor
  · linarith
  · exact sub_le_self _ (by positivity)

theorem combine {a b t u x y g : ℝ}
    (ha : 1 ≤ a) (ha' : a ≤ 3) (hb : 0 ≤ b)
    (ht : 0 < t) (ht' : t ≤ 1/4096) (hu : (17/16)*t ≤ u)
    (hx : x ≤ a * t^8 * (1 + 135*t))
    (hy0 : 0 ≤ y) (hy : y ≤ 2*a*t^6)
    (hg : g ≤ 2*b*t^8) :
    2*x + y^2 + g ≤ (a+b)*(2*t^8)*(1+128*u) := by
  have ha0 : 0 < a := by linarith
  have ht3 : t^3 ≤ (1/4096:ℝ)^3 := pow_le_pow_left₀ ht.le ht' _
  have hcost : 2*a*t^3 ≤ 1 := by
    have hz := mul_le_mul ha' ht3 (by positivity) (by norm_num)
    linarith
  have hy2 : y^2 ≤ 2*a*t^8*t := by
    apply (pow_le_pow_left₀ hy0 hy 2).trans
    convert mul_le_mul_of_nonneg_right hcost (show 0 ≤ 2*a*t^9 by positivity) using 1 <;> ring
  calc
    _ ≤ 2*(a*t^8*(1+135*t)) + 2*a*t^8*t + 2*b*t^8 := by linarith
    _ ≤ (a+b)*(2*t^8)*(1+136*t) := by
      linarith [show 0 ≤ 272*b*t^9 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem eighth {x y : ℝ} (hy : 0 ≤ y) (h : x^8 ≤ y^8) : x ≤ y := by
  by_contra! hxy
  exact (not_le.mpr (pow_lt_pow_left₀ hxy hy (by decide : (8:ℕ) ≠ 0))) h

theorem near_scale {t : ℝ} (ht : 0 < t) (h : t ≤ 1/4096) :
    1/(1-t)^2 ≤ 1+3*t ∧
    (1+3*t)*(1+128*((1+t)*t)) ≤ 1+135*t ∧
    (1+3*t) * t^8 ≤ ((1+t)*t)^8 := by
  have h1 : 0 < 1-t := by linarith
  have ht2 := mul_le_mul_of_nonneg_right h ht.le
  have ht3 := mul_le_mul_of_nonneg_right h (sq_nonneg t)
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, ?_, ?_⟩
  · linarith [show 0 ≤ t^3 by positivity]
  · linarith
  · rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h8 : 1+3*t ≤ (1+t)^4 := by
      nlinarith [show 0 ≤ t^3 by positivity, show 0 ≤ t^4 by positivity]
    exact h8.trans (pow_le_pow_right₀ (by linarith) (by decide))

/-- Adaptive propagation lemma. The initial transfer tail h has at most quadratic
    growth under contraction of distances. R is any admissible radius schedule. -/
theorem transfer (h : ℝ → ℝ) (e : ℕ → ℝ → ℝ) (R : ℕ → ℝ)
    (hp : ∀ d, 0 < d → 0 < h d)
    (hm : ∀ x y, 0 < x → x ≤ y → h y ≤ h x)
    (hs : ∀ d c, 0 < d → 0 < c → c ≤ 1 → h (c*d) ≤ (1/c^2)*h d)
    (hr0 : R 0 = 0)
    (hr : ∀ j, 2*R j ≤ R (j+1))
    (tiny : ∀ j D, R (j+1) - 2*R j < D → Z h j D ≤ (1/4096:ℝ)^8)
    (hn : ∀ j d, 0 ≤ e j d)
    (h0 : ∀ d, 0 < d → e 0 d ≤ h d)
    (rec : ∀ j d q, 0 < q → 2*q < d →
      e (j+1) d ≤ 2*e j (d-q) + (e j q)^2 + h (d-2*q)) :
    ∀ j d u, R j < d → 0 ≤ u → Z h j (d-R j) ≤ u^8 →
      e j d ≤ coeff j * Z h j (d-R j) * (1+128*u) := by
  have hrp : ∀ j, 0 ≤ R j := by
    intro j
    induction j with
    | zero => rw [hr0]
    | succ j ih => linarith [hr j]
  intro j
  induction j with
  | zero =>
    intro d u hd hu _
    rw [hr0] at hd
    have hp' := hp d hd
    simp only [Z, coeff, hr0, sub_zero, pow_zero, div_one, one_mul]
    nlinarith [h0 d hd]
  | succ j ih =>
    intro d u hd hu hz
    let D := d-2*R j
    have hD : 0 < D := by dsimp [D]; linarith [hr j]
    have hz0 : 0 < Z h j D := mul_pos (by positivity) (hp D hD)
    let t := (Z h j D) ^ ((8:ℝ)⁻¹)
    have ht : 0 < t := Real.rpow_pos_of_pos hz0 _
    have heq : t^8 = Z h j D := by
      dsimp [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le]
      norm_num
    have ht' : t ≤ 1/4096 :=
      eighth (by norm_num) (heq.le.trans (tiny j D (by dsimp [D]; linarith)))
    have hgap : 2*t^8 ≤ Z h (j+1) (d-R (j+1)) := by
      rw [heq]
      unfold Z
      rw [pow_succ, mul_comm (2^j:ℝ) 2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hm (d-R (j+1)) D (by linarith) (by dsimp [D]; linarith [hr j]))
        (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j)) (by norm_num : (0:ℝ) ≤ 2)
    have hu' : 17/16*t ≤ u := by
      apply eighth hu
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right (by norm_num : (17/16:ℝ)^8 ≤ 2)
        (by positivity : 0 ≤ t^8)).trans (hgap.trans hz)
    let q := R j+t*D
    have hq : R j < q := lt_add_of_pos_right _ (by positivity)
    have hdq : 2*q < d := by
      have hmul := mul_lt_mul_of_pos_right (by linarith : t < 1/2) hD
      dsimp [q,D] at *
      linarith
    have sc (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
        Z h j (c*D) ≤ (1/c^2)*t^8 := by
      rw [heq]
      unfold Z
      rw [mul_left_comm (1/c^2)]
      exact mul_le_mul_of_nonneg_left (hs _ _ hD hc hc') (by positivity)
    obtain ⟨ha,ha'⟩ := coeff_bounds j
    have ha0 : 0 < coeff j := by linarith
    have hx : e j (d-q) ≤ coeff j * t^8 * (1+135*t) := by
      obtain ⟨h1,h2,h3⟩ := near_scale ht ht'
      have h4 : Z h j (d-q-R j) ≤ (1+3*t)*t^8 := by
        rw [show d-q-R j = (1-t)*D by dsimp [q,D]; ring]
        exact (sc _ (by linarith) (by linarith)).trans
          (mul_le_mul_of_nonneg_right h1 (by positivity))
      apply (ih (d-q) ((1+t)*t) (by linarith) (by positivity) (h4.trans h3)).trans
      calc
        _ ≤ coeff j * ((1+3*t)*t^8) * (1+128*((1+t)*t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 ha0.le) (by positivity)
        _ = coeff j * t^8 * ((1+3*t)*(1+128*((1+t)*t))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hy : e j q ≤ 2*coeff j*t^6 := by
      have h4 : Z h j (q-R j) ≤ t^6 := by
        rw [show q-R j = t*D by dsimp [q]; ring]
        apply (sc t ht (by linarith)).trans
        field_simp
        ring_nf
        exact le_rfl
      have h5 := (pow_le_pow_left₀ ht.le ht' 6).trans
        (by norm_num : (1/4096:ℝ)^6 ≤ (1/128:ℝ)^8)
      apply (ih q (1/128) hq (by norm_num) (h4.trans h5)).trans
      linarith [mul_le_mul_of_nonneg_left h4 ha0.le]
    have hg : h (d-2*q) ≤ 2*(1/2^j)*t^8 := by
      have h1 : (1:ℝ)/(1-2*t)^2 ≤ 2 := by
        have hpos : 0 < 1-2*t := by linarith
        rw [div_le_iff₀ (sq_pos_of_pos hpos)]
        nlinarith
      rw [show d-2*q = (1-2*t)*D by dsimp [q,D]; ring, heq]
      unfold Z
      apply (hs D (1-2*t) hD (by linarith) (by linarith)).trans
      convert mul_le_mul_of_nonneg_right h1 (hp D hD).le using 1
      field_simp
    apply (rec j d q (by linarith [hrp j]) hdq).trans
    apply (combine ha ha' (by positivity) ht ht' hu' hx (hn j q) hy hg).trans
    rw [coeff_step]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap (by positivity)) (by positivity)

#print axioms combine
#print axioms transfer
end AdaptiveCut
