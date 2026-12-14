import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Section 14, inequality (18). T is a supremal transfer functional.
   m is the Hilbert norm, n is the weighted input norm. The split is
   stated for strict lower tests z, so the supremum need not be attained.
   This lemma does not assume that a projection preserves the weighted norm. -/
set_option maxHeartbeats 550000
noncomputable section
namespace MomentCut

def budget (k : ℝ) := k^2 + 2*k + 2

theorem step {a b g f k r r₀ x y u v w : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hf : 2*a + b^2 + g ≤ f)
    (hk : 1 ≤ k) (hr : 0 ≤ r₀) (hr' : r₀ ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : u ≤ x) (hv : v ≤ k*y) (hw : w ≤ b*x + r*y) :
    (a*u + r*v) + (a*x + r*y) + (b*w + r*(k*v)) + (g*u + r₀*v)
       ≤ f*x + (r*budget k)*y := by
  have hrp := hr.trans hr'
  have hkp : 0 ≤ k := by linarith
  have v₁ := mul_le_mul_of_nonneg_left hv hrp
  have v₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hkp) hrp
  have v₃ := (mul_le_mul_of_nonneg_left hv hr).trans
    (mul_le_mul_of_nonneg_right hr' (mul_nonneg hkp hy))
  have hbw := mul_le_mul_of_nonneg_left hw hb
  have hby := mul_le_mul_of_nonneg_right hb' (mul_nonneg hrp hy)
  have hfx := mul_le_mul_of_nonneg_right hf hx
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hu hg,
    v₁, v₂, v₃, hbw, hby, hfx]

theorem compose {E : Type*} (m n : E → ℝ) (T : ℕ → ℝ → E → ℝ)
    (F : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (k r₀ : ℝ)
    (hm : ∀ x, 0 ≤ m x) (hn : ∀ x, 0 ≤ n x)
    (hg : ∀ d, 0 ≤ g d)
    (hk : 1 ≤ k) (hr : 0 ≤ r₀)
    (hf : ∀ j d, 0 ≤ F j d ∧ F j d ≤ 1)
    (hcap : ∀ j d x, T j d x ≤ m x)
    (hinit : ∀ d x, 0 < d → T 0 d x ≤ F 0 d * m x + r₀ * n x)
    (hprofile : ∀ j d, 0 < d → F (j+1) d < 1 →
      ∃ l, 0 < l ∧ 2*l < d ∧ 2*F j (d-l) + F j l ^ 2 + g (d-2*l) ≤ F (j+1) d)
    (hsplit : ∀ j d l x z, 0 < l → 2*l < d → z < T (j+1) d x →
      ∃ y w, m y ≤ m x ∧ n y ≤ k*n x ∧ m w ≤ T j l x ∧ n w ≤ k*n y ∧
        z ≤ T j (d-l) y + T j (d-l) x + T j l w + (g (d-2*l)*m y + r₀*n y)) :
    ∀ j d x, 0 < d → T j d x ≤ F j d * m x + (r₀ * budget k ^ j) * n x := by
  have hk1 : 1 ≤ budget k := by unfold budget; nlinarith [sq_nonneg k]
  intro j
  induction j with
  | zero =>
    intro d x hd
    simpa only [pow_zero, mul_one] using hinit d x hd
  | succ j ih =>
    intro d x hd
    have hrj : r₀ ≤ r₀ * budget k ^ j :=
      le_mul_of_one_le_right hr (one_le_pow₀ hk1)
    by_cases small : F (j+1) d < 1
    · obtain ⟨l, hl, hld, hf'⟩ := hprofile j d hd small
      have hdl : 0 < d-l := by linarith
      apply le_of_forall_lt_imp_le_of_dense
      intro z hz
      obtain ⟨y, w, hy, hny, hw, hnw, hz'⟩ := hsplit j d l x z hl hld hz
      have hw' := hw.trans (ih l x hl)
      have hw₁ := (ih l w hl).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hnw (hr.trans hrj)))
      apply hz'.trans
      apply (add_le_add (add_le_add (add_le_add (ih (d-l) y hdl)
        (ih (d-l) x hdl)) hw₁) le_rfl).trans
      rw [pow_succ, ← mul_assoc r₀ (budget k ^ j)]
      exact step (hf j l).1 (hf j l).2 (hf j (d-l)).1 (hg _) hf'
        hk hr hrj (hm x) (hn x) hy hny hw'
    · have hone : F (j+1) d = 1 := le_antisymm (hf _ _).2 (le_of_not_gt small)
      rw [hone, one_mul]
      apply (hcap _ _ _).trans
      exact le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg hr (pow_nonneg (by linarith : 0 ≤ budget k) _)) (hn x))

theorem freq {i j : ℝ} (h : 0 ≤ i+j) (h' : j ≤ i) :
    2 * max j 0 ≤ i+j ∧ |j| ≤ i := by
  constructor
  · rcases le_total j 0 with hj | hj
    · rw [max_eq_right hj]; linarith
    · rw [max_eq_left hj]; linarith
  · exact abs_le.mpr ⟨by linarith, h'⟩

#print axioms step
#print axioms compose
#print axioms freq
end MomentCut
