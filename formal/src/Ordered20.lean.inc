open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/- Ordered detection of k different letters at consecutive blocks.
   The first component is the next block index. -/
abbrev State20 := ℕ × Finset ℕ
def step20 (B : ℕ → Finset ℕ) (k : ℕ) (s : State20) (x : ℕ) : State20 :=
  if x ∈ B s.1 ∧ x ∉ s.2 then
    if k ≤ s.2.card + 1 then (s.1+1, ∅) else (s.1, insert x s.2)
  else s

def run20 (B : ℕ → Finset ℕ) (k : ℕ) (s : State20) (w : List ℕ) : State20 :=
  w.foldl (step20 B k) s

def score20 (k : ℕ) (s : State20) : ℕ := s.1*k + s.2.card

variable (B : ℕ → Finset ℕ) (k : ℕ) (s : State20) (x : ℕ)
theorem no_change20 (h : x ∉ B s.1) : step20 B k s x = s := by
  simp [step20,h]

theorem repeated20 (h : x ∈ s.2) : step20 B k s x = s := by
  simp [step20,h]

theorem first_completion20 (h : x ∈ B s.1) (hx : x ∉ s.2)
    (he : k = s.2.card + 1) : step20 B k s x = (s.1+1,∅) := by
  simp [step20,h,hx,he]

theorem unfinished20 (h : x ∈ B s.1) (hx : x ∉ s.2)
    (he : s.2.card + 1 < k) : step20 B k s x = (s.1,insert x s.2) := by
  simp [step20,h,hx,not_le.mpr he]

theorem step_valid20 (hs : s.2.card < k) :
    (step20 B k s x).2.card < k := by
  unfold step20
  split
  · rename_i h
    split
    · simp only [Finset.card_empty]
      omega
    · simpa only [Finset.card_insert_of_notMem h.2] using
        (show s.2.card+1 < k by omega)
  · exact hs

theorem step_monotone20 : s.1 ≤ (step20 B k s x).1 := by
  unfold step20
  split
  · split <;> simp
  · exact le_rfl

theorem step_score20 :
    score20 k (step20 B k s x) ≤ score20 k s + 1 := by
  unfold step20
  split
  · rename_i h
    split
    · simp only [score20,Finset.card_empty, Nat.add_mul,one_mul]
      omega
    · simp only [score20, Finset.card_insert_of_notMem h.2]
      omega
  · omega

theorem run_cons20 (w : List ℕ) :
    run20 B k s (x::w) = run20 B k (step20 B k s x) w := rfl

theorem run_append20 (u v : List ℕ) :
    run20 B k s (u++v) = run20 B k (run20 B k s u) v := by
  simp only [run20,List.foldl_append]

theorem run_valid20 (w : List ℕ) (hs : s.2.card < k) :
    (run20 B k s w).2.card < k := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih _ (step_valid20 B k s a hs)

theorem run_monotone20 (w : List ℕ) :
    s.1 ≤ (run20 B k s w).1 := by
  induction w generalizing s with
  | nil => exact le_rfl
  | cons a w ih => exact (step_monotone20 B k s a).trans (ih _)

theorem run_score20 (w : List ℕ) :
    score20 k (run20 B k s w) ≤ score20 k s + w.length := by
  induction w generalizing s with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [run_cons20,List.length_cons]
    have h := ih (step20 B k s a)
    have ht := step_score20 B k s a
    omega

theorem distinct_cost20 (w : List ℕ) {m : ℕ}
    (h : m ≤ (run20 B k (0,∅) w).1) : m*k ≤ w.length := by
  have h₁ := Nat.mul_le_mul_right k h
  have h₂ := run_score20 B k (0,∅) w
  simp only [score20,zero_mul,Finset.card_empty,zero_add] at h₂
  omega

theorem completion_persists20 (u v : List ℕ) {m : ℕ}
    (h : m ≤ (run20 B k s u).1) : m ≤ (run20 B k s (u++v)).1 := by
  rw [run_append20]
  exact h.trans (run_monotone20 B k _ v)

theorem same_set20 (hs : s.2 ⊆ B s.1) :
    (step20 B k s x).2 ⊆ B (step20 B k s x).1 := by
  unfold step20
  split
  · rename_i hx
    split
    · exact Finset.empty_subset _
    · exact Finset.insert_subset hx.1 hs
  · exact hs

theorem run_set20 (w : List ℕ) (hs : s.2 ⊆ B s.1) :
    (run20 B k s w).2 ⊆ B (run20 B k s w).1 := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih _ (same_set20 B k s a hs)

end SpinCut
end
