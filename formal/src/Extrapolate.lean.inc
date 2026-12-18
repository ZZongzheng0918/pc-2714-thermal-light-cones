open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A discrete signal. Frequencies need not be distinct or separated. -/
def tones (ω : ℕ → ℂ) (v : ℕ → E) (k t : ℕ) : E :=
  ∑ j ∈ Finset.range k, (ω j)^t • v j

theorem cancel_tone (ω : ℕ → ℂ) (v : ℕ → E) (k t : ℕ) :
    tones ω v (k+1) (t+1) - ω k • tones ω v (k+1) t =
    tones ω (fun j => (ω j - ω k) • v j) k t := by
  unfold tones
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
  have eq (j : ℕ) : (ω j)^(t+1) • v j - ω k • (ω j)^t • v j =
      (ω j)^t • (ω j - ω k) • v j := by
    rw [smul_smul, smul_smul, ← sub_smul, pow_succ, mul_sub, mul_comm (ω k)]
  simp_rw [eq]
  simp

/-- Discrete extrapolation by cancellation and Pascal's identity. -/
theorem extrapolate_tones (ω : ℕ → ℂ) (v : ℕ → E) (k : ℕ) (ε : ℝ) (he : 0 ≤ ε)
    (unit : ∀ i ≤ k, ‖ω i‖ = 1)
    (small : ∀ i ≤ k, ‖tones ω v (k+1) i‖ ≤ ε)
    (N : ℕ) (hN : k ≤ N) :
    ‖tones ω v (k+1) N‖ ≤ 3^k * (N.choose k : ℝ) * ε := by
  induction k generalizing v ε N with
  | zero =>
    have u := unit 0 le_rfl
    have h := small 0 le_rfl
    simpa [tones,norm_smul,norm_pow,u] using h
  | succ k ih =>
    let w := fun j => (ω j - ω (k+1)) • v j
    have hs (j : ℕ) (hj : j ≤ k) : ‖tones ω w (k+1) j‖ ≤ 2*ε := by
      unfold w
      rw [← cancel_tone]
      apply (norm_sub_le _ _).trans
      rw [norm_smul, unit _ le_rfl, one_mul, two_mul]
      exact add_le_add (small _ (by omega)) (small _ (by omega))
    have induct (n : ℕ) (hn : k ≤ n) :
        ‖tones ω v (k+1+1) n‖ ≤ ε + 2 * 3^k * (n.choose (k+1) : ℝ) * ε := by
      induction n, hn using Nat.le_induction with
      | base =>
        exact (small k (by omega)).trans (le_add_of_nonneg_right (by positivity))
      | succ n hn hprev =>
        have hdiff := ih w (2*ε) (by positivity) (fun i hi => unit i (by omega)) hs n hn
        unfold w at hdiff
        rw [← cancel_tone] at hdiff
        have tri := norm_le_norm_sub_add (tones ω v (k+1+1) (n+1))
          (ω (k+1) • tones ω v (k+1+1) n)
        rw [norm_smul, unit _ le_rfl, one_mul] at tri
        rw [Nat.choose_succ_succ, Nat.cast_add]
        linarith only [hdiff,tri,hprev]
    have one : (1:ℝ) ≤ (N.choose (k+1) : ℝ) := by
      exact_mod_cast Nat.choose_pos hN
    have p : 1 ≤ (3:ℝ)^k := one_le_pow₀ (by norm_num)
    have q := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le p one) he
    have f := induct N (by omega)
    rw [pow_succ]
    linarith only [f,q]

theorem extrapolate_approx (ω : ℕ → ℂ) (v : ℕ → E) (k N : ℕ)
    (g : ℕ → E) (ε b : ℝ) (he : 0 ≤ ε) (hb : 0 ≤ b)
    (unit : ∀ i ≤ k, ‖ω i‖ = 1) (hN : k ≤ N)
    (small : ∀ i ≤ k, ‖g i‖ ≤ ε)
    (approx : ∀ i ≤ N, ‖g i - tones ω v (k+1) i‖ ≤ b) :
    ‖g N‖ ≤ b + 3^k * (N.choose k : ℝ) * (ε+b) := by
  have early (i : ℕ) (hi : i ≤ k) : ‖tones ω v (k+1) i‖ ≤ ε+b := by
    have h := norm_le_norm_sub_add (tones ω v (k+1) i) (g i)
    rw [norm_sub_rev] at h
    exact h.trans ((add_le_add (approx _ (hi.trans hN)) (small _ hi)).trans (add_comm b ε).le)
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (approx N le_rfl)
    (extrapolate_tones ω v k (ε+b) (by positivity) unit early N hN))

end

end SpinCut
end
