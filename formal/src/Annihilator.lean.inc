open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
/-- Product of first-order shift differences. -/
def annih : List ℂ → (ℕ → ℂ) → (ℕ → ℂ)
  | [], f => f
  | a :: l, f => annih l (fun n => f (n+1) - a * f n)

def circleList (l : List ℂ) : Prop := ∀ a ∈ l, ‖a‖ = 1

theorem circle_tail {a : ℂ} {l : List ℂ} (h : circleList (a :: l)) :
    circleList l := fun z hz => h z (List.mem_cons_of_mem _ hz)

theorem first_cost {a : ℂ} {f : ℕ → ℂ} {n : ℕ} {ε : ℝ}
    (u : ‖a‖ = 1) (h : ∀ i ≤ n+1, ‖f i‖ ≤ ε) :
    ∀ j ≤ n, ‖f (j+1) - a * f j‖ ≤ 2*ε := by
  intro j hj
  apply (norm_sub_le _ _).trans
  rw [norm_mul, u, one_mul, two_mul]
  exact add_le_add (h _ (by omega)) (h _ (by omega))

theorem annih_initial (l : List ℂ) (f : ℕ → ℂ) (ε : ℝ)
    (u : circleList l) (h : ∀ i ≤ l.length, ‖f i‖ ≤ ε) :
    ‖annih l f 0‖ ≤ 2^l.length * ε := by
  induction l generalizing f ε with
  | nil => simpa [annih] using h 0 le_rfl
  | cons a l ih =>
    rw [annih, List.length_cons, pow_succ, mul_assoc]
    exact ih _ _ (circle_tail u) (first_cost (u a (by simp)) h)

theorem annih_extrapolate (l : List ℂ) (f : ℕ → ℂ) (ε : ℝ) (N : ℕ)
    (he : 0 ≤ ε) (u : circleList l)
    (h : ∀ i ≤ l.length, ‖f i‖ ≤ ε)
    (last : ∀ i, ‖annih l f i‖ ≤ 2^l.length * ε) :
    ‖f N‖ ≤ 3^l.length * ((N+l.length).choose l.length : ℝ) * ε := by
  induction l generalizing f ε N with
  | nil => simpa [annih] using last N
  | cons a l ih =>
    have au := u a (by simp)
    have hs := first_cost (f:=f) (n:=l.length) au h
    have las (n : ℕ) :
        ‖annih l (fun j => f (j+1) - a * f j) n‖ ≤ 2^l.length * (2*ε) := by
      simpa only [annih, List.length_cons, pow_succ, mul_assoc] using last n
    have step (n : ℕ) : ‖f n‖ ≤
        ε + 2 * 3^l.length * ((n+l.length).choose (l.length+1) : ℝ) * ε := by
      induction n with
      | zero => exact (h 0 (Nat.zero_le _)).trans (le_add_of_nonneg_right (by positivity))
      | succ n prev =>
        have di := ih _ _ n (by positivity) (circle_tail u) hs las
        have tri := norm_le_norm_sub_add (f (n+1)) (a*f n)
        rw [norm_mul, au, one_mul] at tri
        rw [Nat.succ_add, Nat.choose_succ_succ, Nat.cast_add]
        linarith only [di,tri,prev]
    have p : 1 ≤ (3:ℝ)^l.length := one_le_pow₀ (by norm_num)
    have q := mul_le_mul_of_nonneg_right p he
    have one : (1:ℝ) ≤ ((N+l.length).choose l.length : ℝ) := by
      exact_mod_cast Nat.choose_pos (show l.length ≤ N+l.length by omega)
    have q' := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ 3^l.length * ε)
    have pp := show 0 ≤ ((N+l.length).choose (l.length+1) : ℝ) * 3^l.length * ε by positivity
    have hN := step N
    rw [List.length_cons, Nat.add_succ N l.length, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    linarith only [q,q',hN,pp,he]

def shiftSymbol (l : List ℂ) (z : ℂ) : ℂ :=
  (l.map (fun a => z-a)).prod

theorem annih_modes {ι : Type*} (s : Finset ι) (z c : ι → ℂ) (l : List ℂ) (n : ℕ) :
    annih l (fun j => ∑ i ∈ s, c i * z i ^ j) n =
      ∑ i ∈ s, (c i * shiftSymbol l (z i)) * z i ^ n := by
  induction l generalizing c with
  | nil => simp [annih,shiftSymbol]
  | cons a l ih =>
    rw [annih]
    have e : (fun j => (∑ i ∈ s, c i*z i^(j+1)) - a*(∑ i ∈ s, c i*z i^j)) =
        fun j => ∑ i ∈ s, (c i*(z i-a))*z i^j := by
      funext j
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [e,ih]
    simp [shiftSymbol, mul_assoc]

/-- Coefficients aligned after filtering only require a bound at time zero. -/
theorem aligned_modes {ι : Type*} (s : Finset ι) (z c : ι → ℂ) (l : List ℂ)
    (ε : ℝ) (he : 0 ≤ ε) (N : ℕ) (u : circleList l)
    (hz : ∀ i ∈ s, ‖z i‖ = 1)
    (small : ∀ j ≤ l.length, ‖∑ i ∈ s, c i * z i ^ j‖ ≤ ε)
    (align : ∑ i ∈ s, ‖c i * shiftSymbol l (z i)‖ ≤ ‖∑ i ∈ s, c i * shiftSymbol l (z i)‖) :
    ‖∑ i ∈ s, c i * z i ^ N‖ ≤
      3^l.length * ((N+l.length).choose l.length : ℝ) * ε := by
  let f := fun j : ℕ => ∑ i ∈ s, c i * z i ^ j
  have init := annih_initial l f ε u small
  unfold f at init
  rw [annih_modes] at init
  simp only [pow_zero,mul_one] at init
  apply annih_extrapolate l f ε N he u small
  intro j
  unfold f
  rw [annih_modes]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (align.trans init))
  intro i hi
  rw [norm_mul, norm_pow, hz i hi, one_pow, mul_one]

end SpinCut
end
