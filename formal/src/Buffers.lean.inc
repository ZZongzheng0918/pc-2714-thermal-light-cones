open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- A nested family of physical cuts. The two endpoints may be
    arbitrarily large. The number of intervening buffers is m. -/
structure Mesh (n m : ℕ) (w : ℝ) where
  R : ℕ → Finset (Fin n)
  nested : Antitone R
  last : R (m+1) = ∅
  line : ∀ k, ∃ a : ℕ, Straight (R k) a
  gap : ∀ k i j, i ∉ R k → j ∈ R (k+1) → w ≤ siteDistance i j

variable {m : ℕ} {w α γ J : ℝ} (P : Bonds α J H) (M : Mesh n m w)

theorem mesh_empty (k : ℕ) (h : m < k) : M.R k = ∅ :=
  Finset.Subset.antisymm ((M.nested h).trans (le_of_eq M.last)) (Finset.empty_subset _)

def forbidden (M : Mesh n m w) (i j : Fin n) : Prop :=
  w ≤ siteDistance i j ∧ ∃ k ∈ Finset.range (m+1), ¬(i ∈ M.R k ↔ j ∈ M.R k)

open scoped Classical in
def trim (i j : Fin n) := if forbidden M i j then 0 else P.q i j

def trimmed :=
  (∑ i, P.p i) + (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), trim P M i j)

def trimBonds (hj : 0 ≤ J) : Bonds α J (trimmed P M) where
  p := P.p
  q := trim P M
  total := rfl
  site := P.site
  pair := by
    intro i j h
    unfold trim
    split
    · exact ⟨zero_support _,norm_zero.le.trans
        (mul_nonneg hj (Real.rpow_nonneg (abs_nonneg _) _)),conjTranspose_zero⟩
    · exact P.pair i j h

include P in
theorem total_herm : H.IsHermitian := by
  change Hᴴ = H
  rw [P.total,conjTranspose_add,conjTranspose_sum,conjTranspose_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => (P.site i).2.2.eq)
  · apply Finset.sum_congr rfl
    intro i _
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl (fun j h => (P.pair i j (Finset.mem_filter.mp h).2).2.2.eq)

theorem long_weight (hw : 0 < w) (hg : γ ≤ α) {r : ℝ} (hr : w ≤ r) :
    r ^ (-α) ≤ w^(γ-α) * r^(-γ) := by
  have hr' := hw.trans_le hr
  rw [show -α = (γ-α) + -γ by ring,Real.rpow_add hr']
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hw hr (by linarith : γ-α ≤ 0)) (by positivity)

theorem trim_error (hw : 0 < w) (hj : 0 ≤ J) (hg : 2 < γ) (hga : γ ≤ α) :
    ‖H - trimmed P M‖ ≤ ((m:ℝ)+1) * (J*w^(γ-α)*edgeSeries γ) := by
  classical
  let fee (k : ℕ) (i j : Fin n) :=
    if ¬(i ∈ M.R k ↔ j ∈ M.R k) then J*w^(γ-α)*siteDistance i j ^ (-γ) else 0
  have pos (k i j) : 0 ≤ fee k i j := by
    unfold fee
    split
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
    · exact le_rfl
  have pay (i j : Fin n) (hij : i < j) :
      ‖P.q i j - trim P M i j‖ ≤ ∑ k ∈ Finset.range (m+1), fee k i j := by
    unfold trim
    split
    next h =>
      obtain ⟨hr,k,hk,cross⟩ := h
      apply le_trans _ (Finset.single_le_sum (f:=fun k => fee k i j) (fun k _ => pos k i j) hk)
      unfold fee
      rw [sub_zero,ite_eq_left cross,mul_assoc]
      exact (P.pair i j hij).2.1.trans
        (mul_le_mul_of_nonneg_left (long_weight hw hga hr) hj)
    next =>
      rw [sub_self,norm_zero]
      exact Finset.sum_nonneg (fun k _ => pos k i j)
  let U (i : Fin n) := Finset.univ.filter (fun j => i < j)
  have budget (k : ℕ) : (∑ i, ∑ j ∈ U i, fee k i j) ≤ J*w^(γ-α)*edgeSeries γ := by
    obtain ⟨a,line⟩ := M.line k
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (edge_mass line hg) (by positivity : 0 ≤ J*w^(γ-α)))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold U fee
    rw [← Finset.sum_filter,Finset.filter_filter,Finset.mul_sum]
  have eq : H-trimmed P M = ∑ i, ∑ j ∈ U i, (P.q i j-trim P M i j) := by
    unfold trimmed U
    conv_lhs => lhs; rw [P.total]
    rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_sub_distrib])
  rw [eq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, ∑ j ∈ U i, ∑ k ∈ Finset.range (m+1), fee k i j :=
      Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum (fun j h => pay i j (Finset.mem_filter.mp h).2)))
    _ = ∑ k ∈ Finset.range (m+1), ∑ i, ∑ j ∈ U i, fee k i j := by
      rw [Finset.sum_comm (s:=Finset.range (m+1))]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ ≤ ∑ _k ∈ Finset.range (m+1), J*w^(γ-α)*edgeSeries γ :=
      Finset.sum_le_sum (fun k _ => budget k)
    _ = _ := by simp [nsmul_eq_mul]

/-- Cutting an edge family is an additive operation. Express each new
    connector as a difference of the two adjacent boundary operators. -/
def crossOp (hj : 0 ≤ J) (k : ℕ) :=
  H - (deleteEdges P hj (M.R k)).D

theorem short_inside (hj : 0 ≤ J) {j k : ℕ} (hjk : j < k) :
    Within (M.R j) (crossOp (trimBonds P M hj) M hj k) := by
  intro Y hy
  unfold crossOp
  rw [edge_difference]
  apply Commute.sum_right
  intro u _
  apply Commute.sum_right
  intro v hv
  obtain ⟨lt,cross⟩ := (Finset.mem_filter.mp hv).2
  change Commute Y (trim P M u v)
  have km : k ≤ m := by
    by_contra h
    rw [mesh_empty M k (by omega)] at cross
    simp at cross
  have small : ¬ forbidden M u v → siteDistance u v < w := by
    intro h
    exact lt_of_not_ge (fun hw => h ⟨hw,k,Finset.mem_range.mpr (by omega),cross⟩)
  unfold trim
  split
  · exact Commute.zero_right _
  next h =>
    have sd := small h
    have u' : u ∈ M.R j := by
      by_contra hu
      have uk : u ∉ M.R k := fun he => hu (M.nested hjk.le he)
      have vk : v ∈ M.R k := by tauto
      exact (not_le_of_gt sd) (M.gap j u v hu (M.nested hjk vk))
    have v' : v ∈ M.R j := by
      by_contra hv'
      have vk : v ∉ M.R k := fun he => hv' (M.nested hjk.le he)
      have uk : u ∈ M.R k := by tauto
      rw [dist_symm] at sd
      exact (not_le_of_gt sd) (M.gap j v u hv' (M.nested hjk uk))
    apply hy {u,v} _ _ (P.pair u v lt).1
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact u'
    · exact v'

theorem within_sub {R : Finset (Fin n)} (ha : Within R A) (hb : Within R B) :
    Within R (A-B) :=
  fun Y hy => (ha Y hy).sub_right (hb Y hy)

theorem block_all : restrictBlock P (∅ : Finset (Fin n))ᶜ = H := by
  simpa [restrictBlock] using P.total.symm

theorem mesh_layers (ha : 2 < α) (hj : 0 ≤ J)
    (hin : Away (M.R 0) A) (hout : Within (M.R m) B) :
    Nonempty (Layers (trimmed P M) A B (2*(J*edgeSeries α)) m) := by
  let Q := trimBonds P M hj
  let X := fun k => restrictBlock Q (M.R k)ᶜ
  let Y := fun k => restrictBlock Q (M.R k)
  let D := crossOp Q M hj
  have hd (j : ℕ) : D j = trimmed P M - (Y j + X j) := rfl
  have bd (j : ℕ) : ‖D j‖ ≤ J*edgeSeries α := by
    obtain ⟨a,st⟩ := M.line j
    exact edge_norm Q ha hj st
  have hX (j : ℕ) : Away (M.R j) (X j) := block_left Q _
  have hA (j : ℕ) : Away (M.R j) A :=
    fun T h => hin T (h.trans (M.nested (Nat.zero_le _)))
  have hY (j : ℕ) : Within (M.R j) (Y j-Y (j+1)) := by
    apply within_sub (block_right Q _)
    intro Z hz
    exact block_right Q _ Z (fun T h => hz T (h.trans (M.nested (Nat.le_succ j))))
  have hD (j : ℕ) : Within (M.R j) (D (j+1)-D (j+1+1)) :=
    within_sub (short_inside P M hj (by omega)) (short_inside P M hj (by omega))
  refine ⟨⟨X,fun j => D j-D (j+1),fun j => Y j-Y (j+1),fun _ => block_herm _ _,
    ?_,?_,?_,?_,?_,(hout _ (hX m))⟩⟩
  · unfold X
    rw [M.last,block_all]
  · intro j
    rw [hd,hd]
    abel
  · intro j
    rw [two_mul]
    exact norm_sub_le_of_le (bd _) (bd _)
  · intro j
    exact ⟨(hY j _ (hX j)).symm,(hY j _ (hA j)).symm⟩
  · intro j
    exact ⟨(hD j _ (hX j)).symm,(hD j _ (hA j)).symm⟩

end SpinCut
end
