open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

def Straight (R : Finset (Fin n)) (m : ℕ) : Prop :=
  ∀ i j : Fin n, i < j → ¬(i ∈ R ↔ j ∈ R) → i.val < m ∧ m ≤ j.val

theorem straight_right (n m : ℕ) :
    Straight (Finset.univ.filter (fun i : Fin n => m ≤ i.val)) m := by
  intro i j h h'
  simp at h'
  omega

theorem straight_left (n m : ℕ) :
    Straight (Finset.univ.filter (fun i : Fin n => i.val < m)) m := by
  intro i j h h'
  simp at h'
  omega

def edgeSeries (α : ℝ) : ℝ := ∑' r : ℕ, (r:ℝ)^(1-α)

/-- Charge each crossing edge to its length and the offset of the right
    endpoint from the cut. A length r has at most r distinct slots. -/
theorem edge_mass {R : Finset (Fin n)} {m : ℕ} (hcut : Straight R m)
    {α : ℝ} (ha : 2 < α) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j ∧ ¬(i ∈ R ↔ j ∈ R)),
       (siteDistance i j)^(-α) ≤ edgeSeries α := by
  let f := fun i : Fin n => Finset.univ.filter (fun j => i < j ∧ ¬(i ∈ R ↔ j ∈ R))
  let T := Finset.univ.sigma f
  let k : (Σ _ : Fin n, Fin n) → (Σ _ : ℕ, ℕ) :=
    fun p => ⟨p.2.val-p.1.val,p.2.val-m⟩
  let weight : (Σ _ : ℕ, ℕ) → ℝ := fun p => (p.1:ℝ)^(-α)
  have good (p : Σ _ : Fin n, Fin n) (hp : p ∈ T) :
      p.1.val < m ∧ m ≤ p.2.val := by
    have hh := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    exact hcut _ _ hh.1 hh.2
  have hi : Set.InjOn k (↑T) := by
    rintro ⟨a,b⟩ hab ⟨i,j⟩ hij eq
    have h1 := good ⟨a,b⟩ hab
    have h2 := good ⟨i,j⟩ hij
    have f1 := congrArg Sigma.fst eq
    have f2 := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) eq
    dsimp [k] at f1 f2 h1 h2
    have hj : b = j := by omega
    have ha' : a = i := by omega
    rw [ha',hj]
  have inc : T.image k ⊆ (Finset.range n).sigma (fun r => Finset.range r) := by
    intro p hp
    obtain ⟨⟨i,j⟩,ht,rfl⟩ := Finset.mem_image.mp hp
    have h := good ⟨i,j⟩ ht
    dsimp at h
    rw [Finset.mem_sigma]
    simp only [Finset.mem_range,k]
    omega
  have val (i j : Fin n) (h : i.val < j.val) :
      siteDistance i j = ((j.val-i.val:ℕ):ℝ) := by
    unfold siteDistance
    rw [Nat.cast_sub h.le,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le)),neg_sub]
  have sum : ∑ i, ∑ j ∈ f i, (siteDistance i j)^(-α) = ∑ p ∈ T.image k, weight p := by
    rw [Finset.sum_image hi]
    unfold T
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j h => ?_))
    rw [val i j (Finset.mem_filter.mp h).2.1]
  refine sum.le.trans ((Finset.sum_le_sum_of_subset_of_nonneg inc ?_).trans ?_)
  · intro p _ _
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · rw [Finset.sum_sigma]
    have per (r : ℕ) : ∑ q ∈ Finset.range r, weight ⟨r,q⟩ = (r:ℝ)^(1-α) := by
      simp only [weight, Finset.sum_const, Finset.card_range,nsmul_eq_mul]
      by_cases hr : r = 0
      · rw [hr,Nat.cast_zero,zero_mul,Real.zero_rpow (by linarith : 1-α ≠ 0)]
      · rw [show 1-α = -α+1 by ring,Real.rpow_add_one (by exact_mod_cast hr),mul_comm]
    simp_rw [per]
    exact (Real.summable_nat_rpow.mpr (by linarith : 1-α < -1)).sum_le_tsum _
      (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- The registered decomposition need not be termwise Hermitian.
    Symmetrize locally before deleting any interactions. -/
def hermPart (M : SpinMatrix n d) := (2:ℝ)⁻¹ • (M + Mᴴ)

theorem hermPart_herm (M : SpinMatrix n d) : (hermPart M).IsHermitian := by
  change (hermPart M)ᴴ = hermPart M
  simp [hermPart,add_comm]

theorem hermPart_norm (M : SpinMatrix n d) : ‖hermPart M‖ ≤ ‖M‖ := by
  have h := norm_add_le M Mᴴ
  rw [← star_eq_conjTranspose, norm_star] at h
  unfold hermPart
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),
    ← star_eq_conjTranspose]
  linarith

theorem hermPart_support {T : Finset (Fin n)} (ha : SupportedOn T A) :
    SupportedOn T (hermPart A) := by
  obtain ⟨M,rfl⟩ := ha
  refine ⟨(2:ℝ)⁻¹ • (M+Mᴴ),?_⟩
  ext u v : 1
  have eq : (∀ i, i ∉ T → v i = u i) ↔ (∀ i, i ∉ T → u i = v i) :=
    ⟨fun h i hi => (h i hi).symm,fun h i hi => (h i hi).symm⟩
  simp only [hermPart,Matrix.smul_apply,Matrix.add_apply,conjTranspose_apply,extendByIdentity,of_apply]
  rw [if_congr eq rfl rfl]
  split_ifs <;> simp

theorem zero_support (T : Finset (Fin n)) :
    SupportedOn T (0 : SpinMatrix n d) := by
  refine ⟨0,?_⟩
  ext u v : 1
  simp [extendByIdentity]

structure Bonds (α J : ℝ) (H : SpinMatrix n d) where
  p : Fin n → SpinMatrix n d
  q : Fin n → Fin n → SpinMatrix n d
  total : H = (∑ i, p i) + (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), q i j)
  site : ∀ i, SupportedOn {i} (p i) ∧ ‖p i‖ ≤ J ∧ (p i).IsHermitian
  pair : ∀ i j, i < j →
    SupportedOn {i,j} (q i j) ∧ ‖q i j‖ ≤ J * siteDistance i j ^ (-α) ∧ (q i j).IsHermitian

variable {α J : ℝ}

theorem choose_bonds (hh : IsPowerLawHamiltonian α J H) : Nonempty (Bonds α J H) := by
  obtain ⟨h,p,q,h0,hp,hq⟩ := hh
  refine ⟨⟨fun i => hermPart (p i),fun i j => hermPart (q i j),?_,?_,?_⟩⟩
  · have he : hermPart H = H := by
      rw [hermPart,h.eq,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    conv_lhs => rw [← he,h0]
    simp only [hermPart,conjTranspose_add,conjTranspose_sum,← Finset.smul_sum,
      Finset.sum_add_distrib,← smul_add]
    rw [add_add_add_comm]
  · exact fun i => ⟨hermPart_support (hp i).1,(hermPart_norm _).trans (hp i).2,hermPart_herm _⟩
  · exact fun i j hi => ⟨hermPart_support (hq i j hi).1,
      (hermPart_norm _).trans (hq i j hi).2,hermPart_herm _⟩

variable (P : Bonds α J H)

def restrictBlock (R : Finset (Fin n)) :=
  (∑ i, if i ∈ R then P.p i else 0) +
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), if i ∈ R ∧ j ∈ R then P.q i j else 0

theorem block_herm (R : Finset (Fin n)) : (restrictBlock P R).IsHermitian := by
  change (restrictBlock P R)ᴴ = restrictBlock P R
  unfold restrictBlock
  rw [conjTranspose_add,conjTranspose_sum,conjTranspose_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs
    · exact (P.site i).2.2.eq
    · exact conjTranspose_zero
  · apply Finset.sum_congr rfl
    intro i _
    rw [conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro j h
    split_ifs
    · exact (P.pair i j (Finset.mem_filter.mp h).2).2.2.eq
    · exact conjTranspose_zero

theorem block_right (R : Finset (Fin n)) : Within R (restrictBlock P R) := by
  intro Y hy
  unfold restrictBlock
  apply Commute.add_right
  · apply Commute.sum_right
    intro i _
    split_ifs with h
    · exact hy _ (by simpa using h) _ (P.site i).1
    · exact Commute.zero_right _
  · apply Commute.sum_right
    intro i _
    apply Commute.sum_right
    intro j h
    split_ifs with e
    · exact hy _ (by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact e.1
        · exact e.2) _ (P.pair i j (Finset.mem_filter.mp h).2).1
    · exact Commute.zero_right _

theorem block_left (R : Finset (Fin n)) : Away R (restrictBlock P Rᶜ) := by
  intro T ht Y hy
  unfold restrictBlock
  apply Commute.add_left
  · apply Commute.sum_left
    intro i _
    split_ifs with h
    · exact away_of_disjoint (by simpa using h) (P.site i).1 T ht Y hy
    · exact Commute.zero_left _
  · apply Commute.sum_left
    intro i _
    apply Commute.sum_left
    intro j h
    split_ifs with e
    · exact away_of_disjoint (by simpa using e) (P.pair i j (Finset.mem_filter.mp h).2).1 T ht Y hy
    · exact Commute.zero_left _

def kept (R : Finset (Fin n)) (i j : Fin n) : SpinMatrix n d :=
  if i ∈ R ↔ j ∈ R then P.q i j else 0

theorem block_sum (R : Finset (Fin n)) :
    restrictBlock P R + restrictBlock P Rᶜ = (∑ i, P.p i) +
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), kept P R i j := by
  unfold restrictBlock
  rw [add_add_add_comm,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ R <;> simp [h]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : i ∈ R <;> by_cases hj : j ∈ R <;> simp [kept,hi,hj]

def deleteEdges (hj : 0 ≤ J) (R : Finset (Fin n)) : Decoupled n d R α J where
  D := restrictBlock P R + restrictBlock P Rᶜ
  X := restrictBlock P R
  L := restrictBlock P Rᶜ
  split := rfl
  left := block_left P R
  right := block_right P R
  power := by
    refine ⟨(block_herm P _).add (block_herm P _),P.p,kept P R,block_sum P R,
      fun i => ⟨(P.site i).1,(P.site i).2.1⟩,?_⟩
    intro i j hij
    unfold kept
    split
    · exact ⟨(P.pair i j hij).1,(P.pair i j hij).2.1⟩
    · exact ⟨zero_support _,norm_zero.le.trans
        (mul_nonneg hj (Real.rpow_nonneg (abs_nonneg _) _))⟩

theorem edge_difference (hj : 0 ≤ J) (R : Finset (Fin n)) :
    H - (deleteEdges P hj R).D =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j ∧ ¬(i ∈ R ↔ j ∈ R)), P.q i j := by
  change H - (restrictBlock P R + restrictBlock P Rᶜ) = _
  rw [block_sum]
  conv_lhs => lhs; rw [P.total]
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib,Finset.sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i ∈ R <;> by_cases hj' : j ∈ R <;> simp [kept,hi,hj']

theorem edge_norm (ha : 2 < α) (hj : 0 ≤ J) {R : Finset (Fin n)}
    {m : ℕ} (hcut : Straight R m) :
    ‖H - (deleteEdges P hj R).D‖ ≤ J * edgeSeries α := by
  rw [edge_difference]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (edge_mass hcut ha) hj)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j h
  exact (P.pair i j (Finset.mem_filter.mp h).2.1).2.1

theorem straight_decouple (ha : 2 < α) (hj : 0 ≤ J)
    (hh : IsPowerLawHamiltonian α J H) :
    ∃ P : Bonds α J H, ∀ (R : Finset (Fin n)) (m : ℕ), Straight R m →
      ‖H - (deleteEdges P hj R).D‖ ≤ J * edgeSeries α := by
  obtain ⟨P⟩ := choose_bonds hh
  exact ⟨P,fun _ _ h => edge_norm P ha hj h⟩

end SpinCut
end
