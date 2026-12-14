import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/- Scalar and algebraic portions of the resonance argument. -/
noncomputable section
namespace Resonance

/-- In the exchange algebra X²=Z²=1, ZX=-XZ, conjugating by Z
turns the reverse evolution into the forward one. Scalar matrices
c and s include the imaginary unit in the sine coefficient. -/
theorem tagEcho {R : Type*} [Ring R] (X Z c s : R)
    (hZ : Z*Z=1) (hX : X*X=1) (ha : Z*X = -(X*Z))
    (hc : Z*c=c*Z) (hs : Z*s=s*Z)
    (h1 : X*c=c*X) (h2 : X*s=s*X) (h3 : s*c=c*s) :
    (c+s*X)*Z*(c-s*X)*Z=(c*c+s*s)+(c*s+c*s)*X := by
  have eq : Z*(c-s*X)*Z=c+s*X := by
    rw [mul_sub, hc, ← mul_assoc Z s X,hs, mul_assoc s Z X, ha]
    simp only [mul_neg, sub_neg_eq_add, add_mul, mul_assoc, hZ, mul_one]
  rw [show (c+s*X)*Z*(c-s*X)*Z=(c+s*X)*(Z*(c-s*X)*Z) by noncomm_ring,eq]
  have a : s*X*c=c*s*X := by rw [mul_assoc,h1,← mul_assoc,h3]
  have b : s*X*(s*X)=s*s := by
    rw [← mul_assoc, mul_assoc s X s, h2, ← mul_assoc s s X, mul_assoc, hX, mul_one]
  rw [add_mul,mul_add,mul_add,a,b]
  noncomm_ring

/-- A real two-channel unitary with imaginary off-diagonal entry i*s,
encoded by the pair (c,s). The conjugating involution reverses its sine. -/
theorem relativePhase (a b c d : ℝ) (ha : a*a+b*b=1) (hc : c*c+d*d=1) :
    (a*c+b*d)^2 + (b*c-a*d)^2 = 1 := by
  calc
    _ = (a*a+b*b)*(c*c+d*d) := by ring
    _ = 1 := by rw [ha,hc,one_mul]

/-- A product of nearly inert future factors is bounded away from zero. -/
theorem future (n : ℕ) {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hl : 1-3*p ≤ t) (hsmall : (n:ℝ) * p ≤ 1/8) :
    5/8 ≤ t^n := by
  have aux (i : ℕ) (hi : i ≤ n) : 1-3*(i:ℝ)*p ≤ t^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.cast_succ]
      have h := mul_le_mul_of_nonneg_right (ih (by omega)) ht
      have hm : (i:ℝ) * p ≤ 1/8 := by
        exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : i ≤ n)) hp) hsmall
      have hb : 0 ≤ 1-3*(i:ℝ)*p := by linarith
      have h' := mul_le_mul_of_nonneg_left hl hb
      have hn : 0 ≤ (i:ℝ)*p*p := by positivity
      linarith
  have h := aux n le_rfl
  linarith

/-- The scale power left after multiplication by the velocity weight. -/
theorem residual {L a b : ℝ} (h : 1 ≤ L) (hb : b ≤ 5/2) :
    1 ≤ L ^ (4-2*a) * L ^ (2*a+1-2*b) := by
  rw [← Real.rpow_add (by linarith : 0 < L)]
  exact Real.one_le_rpow h (by linarith)

/-- A finite witness rules out the proposed estimate on a single shell.
 A lower bound Q is supplied by the Hamiltonian calculation. -/
theorem exceeds {L a b g t C c Q : ℝ}
    (hL : 1 ≤ L) (hb : b ≤ 5/2) (hg : 0 ≤ g)
    (hc : 0 < c) (hC : 0 ≤ C) (ht : 0 < t) (ht' : L ^ (2*a-3) ≤ t)
    (big : 2*C < c * L ^ (2*a-4-g))
    (lower : c*t*L ^ (2*a+1-2*b) ≤ Q) :
    C*(t*L^g+L^(2*a-3)) < Q := by
  have h1 : 1 ≤ L^g := Real.one_le_rpow hL hg
  have h2 : L^(2*a-3) ≤ t*L^g := ht'.trans (le_mul_of_one_le_right ht.le h1)
  have h3 := Real.rpow_le_rpow_of_exponent_le hL
    (show 2*a-4 ≤ 2*a+1-2*b by linarith)
  calc
    _ ≤ 2*C*(t*L^g) := by nlinarith [mul_le_mul_of_nonneg_left h2 hC]
    _ < c*L^(2*a-4-g)*(t*L^g) := mul_lt_mul_of_pos_right big (by positivity)
    _ = c*t*(L^(2*a-4-g)*L^g) := by ring
    _ = c*t*L^(2*a-4) := by rw [← Real.rpow_add (by linarith : 0 < L), sub_add_cancel]
    _ ≤ c*t*L^(2*a+1-2*b) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ Q := lower

/-- A posteriori slopes have total squared cost at most their total rise. -/
theorem cutBudget {I : Type*} (s : Finset I) (Q v : I → ℝ)
    (hv : ∀ i ∈ s, v i * (1+Q i) = 1) :
    (∑ i ∈ s, v i ^ 2 * Q i) ≤ ∑ i ∈ s, v i := by
  apply Finset.sum_le_sum
  intro i hi
  have h := congrArg (fun x : ℝ => v i * x) (hv i hi)
  change v i * (v i * (1 + Q i)) = v i * 1 at h
  nlinarith [sq_nonneg (v i)]

/-- If the slope sum is small, few edges can have bounded cost. -/
theorem fewCheap {I : Type*} (s b : Finset I) (Q v : I → ℝ)
    (hs : b ⊆ s) (M D : ℝ) (hm : 0 ≤ M)
    (hv : ∀ i ∈ s, 0 ≤ v i) (he : ∀ i ∈ s, v i * (1+Q i) = 1)
    (hb : ∀ i ∈ b, Q i ≤ M) (hd : (∑ i ∈ s, v i) ≤ D) :
    (b.card : ℝ) ≤ D*(1+M) := by
  have h : (∑ i ∈ b, v i) ≤ ∑ i ∈ s, v i :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => hv i hi)
  calc
    _ = ∑ _i ∈ b, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ b, v i * (1+M) := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := hb i hi
      have hh' := hv i (hs hi)
      nlinarith [he i (hs hi)]
    _ = (∑ i ∈ b, v i)*(1+M) := by rw [Finset.sum_mul]
    _ ≤ D*(1+M) := mul_le_mul_of_nonneg_right (h.trans hd) (by linarith)

/-- Pick disjoint windows [b,b+2L) covering all marked starting
points. Their receiver columns are therefore disjoint as well. -/
theorem scan (L : ℕ → ℕ) (s : Finset ℕ) (hl : ∀ i ∈ s, 0 < L i) :
    ∃ t : Finset ℕ, t ⊆ s ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j → i+2*L i ≤ j) ∧
    s.card ≤ 2 * ∑ i ∈ t, L i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · let b := s.min' ne
      have hbs : b ∈ s := Finset.min'_mem s ne
      have hb : 0 < L b := hl b hbs
      let u := s.filter (fun j => b+2*L b ≤ j)
      have uprop : ∀ j ∈ u, b+2*L b ≤ j := fun j hj => (Finset.mem_filter.mp hj).2
      have bu : b ∉ u := fun h => by have := uprop b h; omega
      have sub : u ⊆ s := Finset.filter_subset _ _
      have strict : u ⊂ s := ⟨sub,fun h => bu (h hbs)⟩
      obtain ⟨t,ht,sep,wt⟩ := ih u strict (fun j hj => hl j (sub hj))
      have bt : b ∉ t := fun h => bu (ht h)
      have count : s.card ≤ 2*L b + u.card := by
        have incl : s ⊆ Finset.Ico b (b + 2*L b) ∪ u := by
          intro j hj
          have hbj : b ≤ j := Finset.min'_le s j hj
          by_cases h : b+2*L b ≤ j
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,h⟩)
          · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hbj,by omega⟩)
        have hc := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
        rw [Nat.card_Ico] at hc
        omega
      refine ⟨insert b t, Finset.insert_subset hbs (ht.trans sub), ?_, ?_⟩
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with rfl | hit <;>
          rcases Finset.mem_insert.mp hj with rfl | hjt
        · omega
        · exact uprop _ (ht hjt)
        · have := uprop _ (ht hit)
          omega
        · exact sep _ hit _ hjt hij
      · rw [Finset.sum_insert bt]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅, by simp⟩

#print axioms scan
#print axioms cutBudget
#print axioms fewCheap
#print axioms tagEcho
#print axioms relativePhase
#print axioms future
#print axioms residual
#print axioms exceeds
end Resonance
