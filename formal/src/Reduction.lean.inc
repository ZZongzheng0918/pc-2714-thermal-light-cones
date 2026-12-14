open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

def rightOf (x y : Fin n) (k : ℕ) : Finset (Fin n) :=
  if x < y then Finset.univ.filter (fun i : Fin n => x.val+k < i.val)
  else Finset.univ.filter (fun i : Fin n => i.val+k < x.val)

theorem right_straight (x y : Fin n) (k : ℕ) : ∃ b, Straight (rightOf x y k) b := by
  unfold rightOf
  split
  · refine ⟨x.val+k+1,?_⟩
    intro i j h w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at w
    omega
  · refine ⟨x.val-k,?_⟩
    intro i j h w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at w
    omega

theorem first_probe (x y : Fin n) (k : ℕ) {r : ℝ} (h : r ≤ k) :
    x ∉ rightOf x y k ∧ Remote (rightOf x y k) x r := by
  have hx : x ∉ rightOf x y k := by unfold rightOf; split <;> simp
  refine ⟨hx,?_⟩
  intro z hz
  have hz' : z ∈ rightOf x y k := by tauto
  unfold rightOf at hz'
  unfold siteDistance
  split at hz'
  · have e : (x.val:ℝ)+k < z.val := by exact_mod_cast (Finset.mem_filter.mp hz').2
    linarith [neg_le_abs ((x.val:ℝ)-z.val)]
  · have e : (z.val:ℝ)+k < x.val := by exact_mod_cast (Finset.mem_filter.mp hz').2
    linarith [le_abs_self ((x.val:ℝ)-z.val)]

theorem last_probe (x y : Fin n) (k : ℕ) {r : ℝ} (hr : 0 < r)
    (h : (k:ℝ)+r ≤ siteDistance x y) :
    y ∈ rightOf x y k ∧ Remote (rightOf x y k) y r := by
  unfold siteDistance at h
  unfold rightOf
  split
  next lt =>
    have he : (x.val:ℝ) ≤ y.val := by exact_mod_cast (show x.val ≤ y.val from lt.le)
    rw [abs_of_nonpos (sub_nonpos.mpr he)] at h
    have hy : x.val+k < y.val := by exact_mod_cast (show (x.val:ℝ)+k < y.val by linarith)
    refine ⟨by simp [hy],?_⟩
    intro z hz
    simp [hy] at hz
    have e : (z.val:ℝ) ≤ x.val+k := by exact_mod_cast hz
    unfold siteDistance
    linarith [le_abs_self ((y.val:ℝ)-z.val)]
  next ge =>
    have he : (y.val:ℝ) ≤ x.val := by exact_mod_cast (show y.val ≤ x.val from le_of_not_gt ge)
    rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
    have hy : y.val+k < x.val := by exact_mod_cast (show (y.val:ℝ)+k < x.val by linarith)
    refine ⟨by simp [hy],?_⟩
    intro z hz
    simp [hy] at hz
    have e : (x.val:ℝ) ≤ z.val+k := by exact_mod_cast hz
    unfold siteDistance
    linarith [neg_le_abs ((y.val:ℝ)-z.val)]

theorem project_bottom : project (⊥ : Slice n d) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  exact (Submodule.mem_bot ℂ).mp (project_mem ⊥ v)

def extendCuts (V : ℕ → Slice n d) (k : ℕ) (a : ℝ) : Slice n d :=
  if a < 0 then ⊥ else V (k + ⌊a⌋₊)

def UnitStep (H : SpinMatrix n d) (V : ℕ → Slice n d) (s C : ℝ) : Prop :=
  ∀ (i j : ℕ) (t : ℝ), i ≤ j → |t| ≤ 1 →
    ‖(1-project (V j))*action H t*project (V i)‖ ≤ C*(1/((j:ℝ)+1-i))^s

theorem extend_step {s C : ℝ} (V : ℕ → Slice n d) (k : ℕ)
    (hs : 0 ≤ s) (hc : 0 ≤ C) (step : UnitStep H V s C)
    (a b t : ℝ) (hab : a < b) (ht : |t| ≤ 1) :
    ‖(1-project (extendCuts V k b))*action H t*project (extendCuts V k a)‖ ≤
      C*(1/(b-a))^s := by
  have hp := sub_pos.mpr hab
  by_cases neg : a < 0
  · have e : extendCuts V k a = ⊥ := by simp [extendCuts,neg]
    rw [e,project_bottom,mul_zero,norm_zero]
    positivity
  have na := le_of_not_gt neg
  have nb := na.trans hab.le
  rw [extendCuts,extendCuts,ite_eq_right (not_lt.mpr nb),ite_eq_right neg]
  have ij := Nat.add_le_add_left (Nat.floor_mono hab.le) k
  refine (step _ _ t ij ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ?_ ?_ hs) hc)
  · apply div_nonneg zero_le_one
    have u : (↑(k+⌊a⌋₊):ℝ) ≤ ↑(k+⌊b⌋₊) := by exact_mod_cast ij
    linarith
  · apply div_le_div_of_nonneg_left zero_le_one hp
    push_cast
    linarith [Nat.floor_le na,Nat.lt_floor_add_one b]

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

variable {α β J K : ℝ}

/-- A family of bounded transports and the corresponding physical cuts. -/
structure TransportFamily (hj : 0 ≤ J) (f : ℝ → ℂ) (β K : ℝ)
    (P : Bonds α J H) (x y : Fin n) where
  chart : ∀ k : ℕ, GibbsChart β H (deleteEdges P hj (rightOf x y k)).D K
  path : ∀ k, Nonempty (CutPath hj f P (rightOf x y k) (chart k))

def segments {hj : 0 ≤ J} {f : ℝ → ℂ} {P : Bonds α J H} {x y : Fin n}
    (U : TransportFamily hj f β K P x y) (k : ℕ) : Slice n d :=
  fiber (U.chart k) (rightOf x y k)

/-- Intermediate formulation. Construct bounded Gibbs transports along cuts,
    and prove a one-unit step on their ranges. There is no probe
    approximation or endpoint commutator hypothesis. -/
def BulkInputAt (d : ℕ) (α β J s : ℝ) (hj : 0 ≤ J) : Prop :=
  ∃ (f : ℝ → ℂ) (K C : ℝ), Integrable f ∧ 1 ≤ K ∧ 0 ≤ C ∧
  ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
  ∃ P : Bonds α J H, ∀ x y : Fin n, x ≠ y →
    ∃ U : TransportFamily hj f β K P x y, UnitStep H (segments U) s C

theorem bare_of_bulk_at {s : ℝ} (ha : 2 < α) (hs : 0 ≤ s) (hj : 0 ≤ J) (bulk : BulkInputAt d α β J s hj) :
    BarePropagationAt d α β J s := by
  obtain ⟨f,K,C,hf,hk,hc,family⟩ := bulk
  refine ⟨K,hk,?_⟩
  intro ζ hz
  obtain ⟨r,rp,locality⟩ := path_locality α J K f hf ha hj hk ζ hz
  refine ⟨C,4*(r+1),hc,?_⟩
  intro n H hh x y hxy far A B hA hB
  obtain ⟨P,choices⟩ := family n H hh
  obtain ⟨U,step⟩ := choices x y hxy
  let a := siteDistance x y
  have ap : 0 < a := lt_of_lt_of_le zero_lt_one (dist_ge_one hxy)
  change 4*(r+1) ≤ a at far
  let k := ⌊a/4⌋₊
  let j := k + ⌊a/2⌋₊
  have lo : r ≤ (k:ℝ) := by unfold k; linarith [Nat.lt_floor_add_one (a/4)]
  have hi : (j:ℝ)+r ≤ a := by
    unfold j k
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ a/4),Nat.floor_le (by positivity : 0 ≤ a/2)]
  obtain ⟨hx,rx⟩ := first_probe x y k lo
  obtain ⟨hy,ry⟩ := last_probe x y j rp hi
  refine ⟨extendCuts (segments U) k,extend_step _ k hs hc step,?_,?_⟩
  · refine ⟨rightOf x y k,_,U.chart k,hx,?_,
      locality n d H A P _ x β _ (U.path k) (right_straight x y k) rx hA⟩
    rw [extendCuts,ite_eq_right (lt_irrefl _),Nat.floor_zero,Nat.add_zero]
    rfl
  · refine ⟨rightOf x y j,deleteEdges P hj _,U.chart j,hy,?_,
      locality n d H B P _ y β _ (U.path j) (right_straight x y j) ry hB⟩
    change extendCuts (segments U) k (a/2) = _
    rw [extendCuts,ite_eq_right (by linarith : ¬ a/2 < 0)]
    rfl

abbrev BulkInput (d : ℕ) (α β J : ℝ) (hj : 0 ≤ J) := BulkInputAt d α β J (α-3/2) hj

theorem bare_of_bulk (ha : 2 < α) (hj : 0 ≤ J) (bulk : BulkInput d α β J hj) :
    BarePropagation d α β J := by
  exact bare_of_bulk_at (s:=α-3/2) ha (by linarith) hj bulk

theorem upper_of_bulk (d : ℕ) (α β J ε : ℝ) (hα : 5/2 < α)
    (hj : 0 ≤ J) (he : 0 < ε) (bulk : BulkInput d α β J hj) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  exact upper_of_bare d α β J ε hα hj he (bare_of_bulk (by linarith) hj bulk)

end SpinCut
end
