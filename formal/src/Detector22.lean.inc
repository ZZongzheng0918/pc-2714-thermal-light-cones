open scoped BigOperators
noncomputable section
namespace MagneticDetector22

theorem directed_weight {a b β u : ℝ} (hβ : 0 ≤ β) (ha : a + u ≤ b) :
    Real.exp (-β*b) ≤ Real.exp (-β*u) * Real.exp (-β*a) := by
  rw [← Real.exp_add, ← mul_add]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (by linarith) (by linarith)

theorem directed_sum {ι : Type*} (s : Finset ι) (E : ι → ℝ)
    (w : ι → ι → ℝ) (β u : ℝ) (hβ : 0 ≤ β)
    (hp : ∀ i j, 0 ≤ w i j)
    (hw : ∀ i j, w i j ≠ 0 → E i + u ≤ E j) :
    (∑ i ∈ s, ∑ j ∈ s, Real.exp (-β*E j) * w i j) ≤
    Real.exp (-β*u) * ∑ i ∈ s, ∑ j ∈ s, Real.exp (-β*E i) * w i j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j _
  by_cases h : w i j = 0
  · simp [h]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (directed_weight hβ (hw i j h)) (hp i j)

theorem powered_price {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (E : ι → ℝ) (η β : ℝ) (hβ : 0 ≤ β)
    (ha : ∀ i j, A i j ≠ 0 → E i + η ≤ E j) (p : ℕ) :
    (∑ i, ∑ j, Real.exp (-β*E j) * ‖(A^p) i j‖^2) ≤
    Real.exp (-β*((p:ℝ)*η)) * ∑ i, ∑ j, Real.exp (-β*E i) * ‖(A^p) i j‖^2 := by
  apply directed_sum Finset.univ E (fun i j => ‖(A^p) i j‖^2) β ((p:ℝ)*η) hβ
  · intro i j
    exact sq_nonneg _
  intro i j hij
  by_contra! h
  have hz := SpectralLadder21.strict_energy_power A E η ha p i j h
  simp [hz] at hij

theorem pivot_iff {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (δ : ℝ) :
    (∀ i ∈ s, b i ≤ a i - δ) ↔ (∀ i ∈ s, δ ≤ a i - b i) := by
  constructor <;> intro hs i hi <;> linarith [hs i hi]

theorem swap_telescope (u g : ℕ → ℝ) (ε : ℝ)
    (hu : ∀ i, u (i+1) ≤ u i + g i + ε) (n : ℕ) :
    u n ≤ u 0 + ∑ i ∈ Finset.range n, g i + (n:ℝ)*ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [hu n]

theorem swap_window (u g : ℕ → ℝ) (ε M : ℝ) (n : ℕ)
    (hu : ∀ i, u (i+1) ≤ u i + g i + ε)
    (hg : ∀ i, g i ≤ M) (he : (n:ℝ)*ε ≤ 1/2)
    (hw : u 0+1 ≤ u n) : 1/2 ≤ (n:ℝ)*M := by
  have hs : (∑ i ∈ Finset.range n, g i) ≤ (n:ℝ)*M := by
    calc
      _ ≤ ∑ _i ∈ Finset.range n, M := Finset.sum_le_sum (fun i _ => hg i)
      _ = _ := by simp
  linarith [swap_telescope u g ε hu n]

theorem energy_tilt_count {z A d r u b e c : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hz : 20*u ≤ z*r/2-A*d*z^2-c) :
    b*(e+u)+(1+b)*(c+A*d*z^2-z*r/2) ≤ b*e-16*(1+b)*u := by
  nlinarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ 1+b by linarith)]

theorem gaussian_window_error {a d h w : ℝ}
    (hd : 0 < d) (hw : 0 < w) (ha : a*w^2=h*d^2) :
    a*w/(2*d)+h*d/(2*w) = a*w/d := by
  field_simp
  linarith

theorem window_entropy {k x cost ent w : ℝ}
    (h : k*x/2 ≤ cost + ent) (he : ent ≤ k*x/4+w) :
    k*x ≤ 4*(cost+w) := by
  linarith

theorem near_response {x y a δ : ℝ} (hδ : 0 < δ)
    (h : δ*(x-y) ≤ a) : x - a/δ ≤ y := by
  have hp := (le_div_iff₀ hδ).mpr (show (x-y)*δ ≤ a by linarith)
  linarith

theorem infrared_remainder {w x z : ℝ}
    (hx : x ≤ 65/100) (hw : w^2*(99/100) ≤ (119/100)^2*x) (hz : 1 ≤ z+w) :
    3/100 ≤ z := by
  nlinarith [sq_nonneg (w-97/100)]

theorem edge_sum_rule {ι : Type*} (s : Finset ι) (w g q : ι → ℝ) (η : ℝ)
    (hη : 0 ≤ η) (hw : ∀ i, 0 ≤ w i) (hg : ∀ i, 0 ≤ g i)
    (hq : ∀ i, g i ≤ η → q i = 1) :
    η*((∑ i ∈ s, w i) - ∑ i ∈ s, q i^2*w i) ≤ ∑ i ∈ s, g i*w i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : g i ≤ η
  · rw [hq i h]
    simpa using mul_nonneg (hg i) (hw i)
  have h0 := mul_nonneg (sq_nonneg (q i)) (hw i)
  exact (mul_le_mul_of_nonneg_left (sub_le_self (w i) h0) hη).trans
    (mul_le_mul_of_nonneg_right (le_of_not_ge h) (hw i))

theorem detector_return {u a b : ℝ} (ha : a ≤ u/4)
    (hb : b ≤ a-u) : b ≤ -3*u/4 := by
  linarith


theorem trial_polynomial {x : ℝ} (h : -1 ≤ x) :
    x+x^2 ≤ x*(1+x)^2 := by
  have hh := mul_nonneg (sq_nonneg x) (show 0 ≤ 1+x by linarith)
  linarith

theorem link_from_trial {D g a b cost y u : ℝ}
    (hd : 1 ≤ D) (hu : D ≤ 4) (hg : 0 < g) (hab : 0 ≤ a*b)
    (hc : 0 ≤ cost) (hx : a*b ≤ u)
    (hy : (g*u-cost)/D ≤ g*y) :
    a*b/4-cost/g ≤ y := by
  have hd' : 0 < D := by linarith
  have hy' := (div_le_iff₀ hd').mp hy
  have h1 := mul_le_mul_of_nonneg_left hx hg.le
  have h2 := mul_le_mul_of_nonneg_right hu (mul_nonneg hg.le hab)
  have h3 := mul_le_mul_of_nonneg_right hd hc
  apply (mul_le_mul_iff_right₀ hg).mp
  apply (mul_le_mul_iff_left₀ hd').mp
  rw [mul_sub, mul_div_cancel₀ _ hg.ne']
  linarith

theorem square_mass_in_batches {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i)^2 ≤ (s.card : ℝ)*∑ i ∈ s, (x i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) x
  simpa using h

theorem summed_links {ι : Type*} (s : Finset ι) (u v : ι → ℝ) (err : ℝ)
    (h : ∀ i ∈ s, u i / 4 - err ≤ v i) :
    (∑ i ∈ s, u i)/4 - (s.card:ℝ)*err ≤ ∑ i ∈ s, v i := by
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul] at hs
  exact hs

theorem odd_gap {ι : Type*} (s : Finset ι) (w g : ι → ℝ)
    (B m : ℝ) (hm : 0 < m) (hw : ∀ i, 0 ≤ w i)
    (ha : (∑ i ∈ s, w i) = m)
    (hb : (∑ i ∈ s, g i*w i) ≤ B) :
    ∃ i ∈ s, 0 < w i ∧ g i ≤ B/m := by
  by_contra! h
  have hi : ∃ i ∈ s, 0 < w i := by
    by_contra! hz
    have h0 := Finset.sum_nonpos hz
    linarith
  obtain ⟨i, his, hip⟩ := hi
  have ht : (∑ j ∈ s, (B/m)*w j) < ∑ j ∈ s, g j*w j := by
    refine Finset.sum_lt_sum ?_ ⟨i, his, mul_lt_mul_of_pos_right (h i his hip) hip⟩
    intro j hj
    rcases (hw j).eq_or_lt with H|H
    · simp [← H]
    exact mul_le_mul_of_nonneg_right (h j hj H).le H.le
  rw [← Finset.mul_sum, ha, div_mul_cancel₀ _ hm.ne'] at ht
  linarith

theorem three_block_scales :
    3*(65:ℝ)>5*77/2 ∧ 3*(77:ℝ)>5*91/2 ∧ 3*(91:ℝ)>5*100/2 := by
  norm_num

end MagneticDetector22
end
