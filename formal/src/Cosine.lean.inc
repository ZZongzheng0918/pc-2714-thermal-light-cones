open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
open scoped ComplexConjugate

def rootPairs : List ℂ → List ℂ
  | [] => []
  | a :: l => a :: conj a :: rootPairs l

theorem rootPairs_length (l : List ℂ) : (rootPairs l).length = 2*l.length := by
  induction l with
  | nil => simp [rootPairs]
  | cons a l ih => simp only [rootPairs,List.length_cons,ih]; omega

theorem paired_unit {l : List ℂ} (u : circleList l) : circleList (rootPairs l) := by
  induction l with
  | nil => simp [circleList,rootPairs]
  | cons a l ih =>
    intro w hw
    simp only [rootPairs,List.mem_cons] at hw
    have h := u a (by simp)
    rcases hw with rfl|rfl|hw
    · exact h
    · simpa using h
    · exact ih (circle_tail u) w hw

theorem unit_pair (z a : ℂ) (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) :
    conj z * (z-a) * (z-conj a) = ((2 * (z.re - a.re) : ℝ) : ℂ) := by
  have zh : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,hz]; norm_num
  have ah : a * conj a = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,ha]; norm_num
  have zm := Complex.add_conj z
  have am := Complex.add_conj a
  push_cast at zm am ⊢
  linear_combination (z - a - conj a) * zh + conj z * ah + zm - am

def alternator (l : List ℂ) (x : ℝ) := (l.map (fun a => 2*(x-a.re))).prod

theorem phase_cancel (l : List ℂ) (u : circleList l) (z : ℂ) (hz : ‖z‖ = 1) :
    (conj z)^l.length * shiftSymbol (rootPairs l) z = (alternator l z.re : ℂ) := by
  induction l with
  | nil => simp [rootPairs,shiftSymbol,alternator]
  | cons a l ih =>
    have e := unit_pair z a hz (u a (by simp))
    have h := ih (circle_tail u)
    simp only [rootPairs,shiftSymbol,alternator,List.map_cons,List.prod_cons,List.length_cons,
      pow_succ,Complex.ofReal_mul] at *
    rw [← h, ← e]
    ring

theorem sign_extrapolation {ι : Type*} (s : Finset ι) (z : ι → ℂ) (c : ι → ℝ)
    (l : List ℂ) (ε : ℝ) (he : 0 ≤ ε) (N : ℕ) (u : circleList l)
    (hz : ∀ i ∈ s, ‖z i‖ = 1)
    (small : ∀ j ≤ 2*l.length,
      ‖∑ i ∈ s, ((c i : ℂ) * (conj (z i))^l.length) * z i ^ j‖ ≤ ε)
    (signs : ∀ i ∈ s, 0 ≤ c i * alternator l (z i).re) :
    ‖∑ i ∈ s, ((c i : ℂ) * (conj (z i))^l.length) * z i ^ N‖ ≤
      3^(2*l.length) * ((N+2*l.length).choose (2*l.length) : ℝ) * ε := by
  rw [← rootPairs_length]
  refine aligned_modes s z _ _ ε he N (paired_unit u) hz ?_ ?_
  · rwa [rootPairs_length]
  let a := fun i => c i * alternator l (z i).re
  have e (i : ι) (hi : i ∈ s) : ((c i : ℂ) * (conj (z i))^l.length) *
      shiftSymbol (rootPairs l) (z i) = (a i : ℂ) := by
    rw [mul_assoc,phase_cancel l u _ (hz i hi)]
    exact (Complex.ofReal_mul _ _).symm
  rw [Finset.sum_congr rfl e, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg signs)]
  apply Finset.sum_le_sum
  intro i hi
  rw [e i hi,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signs i hi)]

end SpinCut
end
