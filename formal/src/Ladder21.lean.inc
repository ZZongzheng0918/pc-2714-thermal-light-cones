noncomputable section
namespace SpectralLadder21

theorem one_sided_square {x y z e : ℝ}
    (h : x ≤ 2*y + 2*z) (k : z ≤ y+e) : x ≤ 4*y+2*e := by
  linarith

theorem transverse_force {h K m s b x : ℝ}
    (h1 : x = 4*h^2*m-4*h*(K*m-s-b)) :
    x + 4*h*(K-h)*m = 4*h*(s+b) := by
  rw [h1]
  ring

theorem force_resolvent {h K m s b w : ℝ} (hh : 0 < h)
    (hK : h < K) (hf : (w^2+4*h*(K-h))*m = 4*h*(s+b)) :
    m = 4*h*(s+b)/(w^2 + 4*h*(K-h)) := by
  have hp : 0 < K-h := sub_pos.mpr hK
  have hz : 0 < w^2+4*h*(K-h) := by positivity
  exact (eq_div_iff hz.ne').mpr (by linarith)

theorem norm_square_step {a b c ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : b^4 ≤ a^2*(c^2+ε*b^2)) :
    (b/a)^2 ≤ (c/b)^2+ε := by
  field_simp
  linarith

theorem ratio_propagate (r : ℕ → ℝ) (ε : ℝ)
    (h : ∀ i, r i ≤ r (i+1)+ε) (m j : ℕ) :
    r m ≤ r (m+j)+(j : ℝ)*ε := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith [h (m+j)]

theorem high_ratio (r : ℕ → ℝ) (ε : ℝ)
    (h : ∀ i, r i ≤ r (i+1)+ε) (m j : ℕ)
    (hm : 36/25 < r m) (hs : (j : ℝ)*ε ≤ 11/25) : 1 < r (m+j) := by
  linarith [ratio_propagate r ε h m j]

theorem small_initial_ratios (u : ℕ → ℝ) (h : ∀ i, u (i+1) ≤ (6/5)*u i)
    (h0 : u 0 ≤ 1) (j : ℕ) : u j ≤ (6/5)^j := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [pow_succ]
    linarith [h j]

theorem spectral_step (q : ℕ → ℝ) (e : ℝ) (h : ∀ i, q i ≤ (q (i+1))/2+e)
    (m j : ℕ) : q m ≤ (1/2)^j * q (m+j)+2*e*(1-(1/2)^j) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    have h1 := ih (m+1)
    rw [show m+1+j=m+(j+1) by omega] at h1
    rw [pow_succ]
    linarith [h m]

theorem strict_energy_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (E : ι → ℝ) (η : ℝ)
    (ha : ∀ i j, A i j ≠ 0 → E i + η ≤ E j)
    (p : ℕ) (i j : ι)
    (h : E j < E i + (p : ℝ)*η) : (A^p) i j = 0 := by
  induction p generalizing i j with
  | zero =>
    have hn : i ≠ j := by
      intro hij
      subst j
      simp at h
    simp [hn]
  | succ p ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hz : A k j = 0
    · rw [hz, mul_zero]
    · have he := ha k j hz
      rw [Nat.cast_succ] at h
      rw [ih i k (by linarith), zero_mul]

theorem edge_exclusion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (E : ι → ℝ) (η : ℝ)
    (ha : ∀ i j, A i j ≠ 0 → E i + η ≤ E j)
    (emin : ℝ) (hb : ∀ i, emin ≤ E i) (p : ℕ) (v : ι → ℂ)
    (hv : ∀ j, v j ≠ 0 → E j < emin + (p : ℝ)*η) :
    (A^p).mulVec v = 0 := by
  funext i
  change (∑ j, (A^p) i j * v j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hz : v j = 0
  · rw [hz, mul_zero]
  · rw [strict_energy_power A E η ha p i j (by linarith [hv j hz, hb i]), zero_mul]

end SpectralLadder21
end
