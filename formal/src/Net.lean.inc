open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
/-- Probability mass at the middle cuts before applying any threshold. -/
def frontMass (V : ℕ → Slice n d) (m : ℕ) (z : HS n d) : ℝ :=
  ∑ i ∈ Finset.range m, contact V (m+i) z ^ 2

/-- The sign is retained both inside the spatial sum and in the time integral. -/
def netRate (H : SpinMatrix n d) (V : ℕ → Slice n d) (m : ℕ) (z : HS n d) : ℝ :=
  ∑ i ∈ Finset.range m,
    let Q := 1-project (V (m+i))
    2 * inner ℝ (Q z) (Q (velocity H z))

theorem net_deriv (hh : H.IsHermitian) (V : ℕ → Slice n d) (m : ℕ)
    (z : HS n d) (t : ℝ) :
    HasDerivAt (fun u => frontMass V m (action H u z))
      (netRate H V m (action H t z)) t := by
  unfold frontMass netRate
  apply HasDerivAt.fun_sum
  intro i _
  let Q := (1-project (V (m+i))).restrictScalars ℝ
  exact (Q.hasFDerivAt.comp_hasDerivAt t (orbit_deriv hh z t)).norm_sq

theorem orbit_cont (hh : H.IsHermitian) (z : HS n d) :
    Continuous (fun t => action H t z) :=
  continuous_iff_continuousAt.mpr (fun t => (orbit_deriv hh z t).continuousAt)

theorem net_cont (hh : H.IsHermitian) (V : ℕ → Slice n d) (m : ℕ)
    (z : HS n d) : Continuous (fun t => netRate H V m (action H t z)) := by
  unfold netRate
  apply continuous_finsetSum
  intro i _
  let Q := 1-project (V (m+i))
  simp_rw [velocity_covariant hh]
  exact continuous_const.mul ((Q.continuous.comp (orbit_cont hh z)).inner
    (𝕜 := ℝ) (Q.continuous.comp (orbit_cont hh (velocity H z))))

theorem net_integral (hh : H.IsHermitian) (V : ℕ → Slice n d) (m : ℕ)
    (z : HS n d) (a b : ℝ) :
    (∫ t in a..b, netRate H V m (action H t z)) =
      frontMass V m (action H b z) - frontMass V m (action H a z) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => net_deriv hh V m z t) ((net_cont hh V m z).intervalIntegrable a b)

theorem mass_initial {V : ℕ → Slice n d} {m : ℕ} {z : HS n d} {δ : ℝ}
    (small : ∀ k < m, contact V (m+k) z ≤ δ) :
    frontMass V m z ≤ m * δ^2 := by
  have h (i : ℕ) (hi : i ∈ Finset.range m) :
      contact V (m+i) z ^ 2 ≤ δ^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (small i (Finset.mem_range.mp hi)) 2
  have a := Finset.sum_le_sum h
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a
  exact a

theorem mass_read {V : ℕ → Slice n d} {m : ℕ} {z : HS n d} {δ : ℝ}
    (hd : 0 < δ) (small : frontMass V m z < m * (2*δ)^2) :
    ∃ k < m, contact V (m+k) z < 2*δ := by
  by_contra! h
  have a := Finset.sum_le_sum (s:=Finset.range m) (fun i hi =>
    pow_le_pow_left₀ (by positivity : 0 ≤ 2*δ) (h i (Finset.mem_range.mp hi)) 2)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a
  exact small.not_ge a

/-- Uniform signed growth from the physical initial state. For each tolerance
    a small fraction of the width can be lost once, even at arbitrarily short times. -/
def NetInput (d : ℕ) {α β J : ℝ} (ha : 2 < α) (hb : 0 < β) (hj : 0 ≤ J) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
  ∃ P : Bonds α J H, ∀ x y : Fin n, x ≠ y → ∀ A : SpinMatrix n d, IsUnitObservable x A →
    let V := segments (chartFamily ha hb hj P x y)
    let r := siteDistance x y
    let m := ⌊r/4⌋₊
    let z := vec (A*omega β H)
    ∀ t : ℝ, |t| ≤ r →
      (∫ u in (0:ℝ)..t, netRate H V m (action H u z)) ≤ m * η + (|t|+1) * C

theorem net_small {V : ℕ → Slice n d} {m : ℕ} {z : HS n d} {δ C t : ℝ}
    (hh : H.IsHermitian) (hp : 0 < δ)
    (init : ∀ k < m, contact V (m+k) z ≤ δ)
    (net : (∫ u in (0:ℝ)..t, netRate H V m (action H u z)) ≤ m * δ^2 + (|t|+1)*C)
    (cap : (|t|+1)*C < m * δ^2) :
    ∃ k < m, contact V (m+k) (action H t z) < 2*δ := by
  rw [net_integral hh, action_zero, one_apply_eq_self] at net
  apply mass_read hp
  linarith only [net,cap,mass_initial init,show 0 ≤ (m:ℝ)*δ^2 by positivity]

set_option maxHeartbeats 660000 in

theorem upper_of_net (d : ℕ) (α β J ε : ℝ) (ha : 2 < α) (hb : 0 < β)
    (hj : 0 ≤ J) (he : 0 < ε) (net : NetInput d ha hb hj) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  let f := bath (pitch β)
  let K := allowance α J f
  have g := growth_bounds α hj f
  have hk : 1 ≤ K := g.1.trans g.2
  have kp : 0 < K := by linarith
  obtain ⟨N,hN,probe⟩ := filtered_fiber α β J K (ε/8) (by linarith) hj hk (by positivity)
  have np : 0 < N := by linarith
  let δ := ε/(8*N)
  have dp : 0 < δ := by unfold δ; positivity
  let ζ := min (δ/K) ((ε/8)/(2*K))
  have zp : 0 < ζ := by unfold ζ; positivity
  obtain ⟨R,rp,near⟩ := path_locality α J K f (bath_filter hb).int ha hj hk ζ zp
  obtain ⟨C,hc,test⟩ := net (δ^2) (by positivity)
  have cp : 0 < C := by linarith
  let L := max (4*(R+1)) (16*C/δ^2+8)
  have lp : 0 < L := by unfold L; positivity
  let M := |2*(2*J + 4*J*tailSum α)| + 1
  have mp : 0 < M := by unfold M; positivity
  let c := min (min 1 (δ^2/(16*C))) (ε/(M*L))
  have c0 : 0 < c := by unfold c; positivity
  refine ⟨c,c0,?_⟩
  intro n H hh x y hxy A B hA hB t ht
  let r := siteDistance x y
  change |t| ≤ c*r at ht
  by_cases far : L ≤ r
  · have rr : 0 < r := lp.trans_le far
    have ht₁ : |t| ≤ r := ht.trans (mul_le_of_le_one_left rr.le
      ((min_le_left _ _).trans (min_le_left _ _)))
    have ht₂ : |t| ≤ δ^2/(16*C)*r := ht.trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) rr.le)
    let m := ⌊r/4⌋₊
    obtain ⟨low,cap⟩ := drift_scale rp cp (by positivity : 0 < δ^2) far ht₂
    obtain ⟨P,hP⟩ := test n H hh
    let U := chartFamily ha hb hj P x y
    let V := segments U
    let z := vec (A*omega β H)
    have init : ∀ k < m, contact V (m+k) z ≤ δ := by
      intro k _
      obtain ⟨hx,rx⟩ := first_probe x y (m+k)
        (show R ≤ ((m+k:ℕ):ℝ) by push_cast; exact low.trans (le_add_of_nonneg_right (by positivity)))
      have q := near n d H A P _ x β _ (U.path (m+k)) (right_straight _ _ _) rx hA
      exact (chart_entry hh.1 (U.chart (m+k)) (fiber_start _ hx hA)).trans
        ((le_div_iff₀ kp).mp (q.trans (min_le_left _ _)))
    obtain ⟨k,hk',small⟩ := net_small hh.1 dp init (hP x y hxy A hA t ht₁) cap
    have farY : ((m+k:ℕ):ℝ)+R ≤ siteDistance x y := by
      have ku : (k:ℝ) < m := by exact_mod_cast hk'
      have mu : (m:ℝ) ≤ r/4 := Nat.floor_le (by positivity)
      change R ≤ (m:ℝ) at low
      change _ ≤ r
      push_cast
      linarith
    obtain ⟨hy,ry⟩ := last_probe x y (m+k) rp farY
    have q := near n d H B P _ y β _ (U.path (m+k)) (right_straight _ _ _) ry hB
    obtain ⟨B₁,B₂,pass,app,size,kill⟩ := probe n d H B y _ (deleteEdges P hj _)
      (U.chart (m+k)) hB hy (q.trans (min_le_right _ _))
    refine (read_contact hh.1 hA.2.1 hB.2.1 hA.2.2 B₁ B₂ pass size V (m+k) kill t).trans ?_
    have bnd := mul_le_mul_of_nonneg_left small.le np.le
    have ident : δ * (8*N) = ε := div_mul_cancel₀ _ (by positivity)
    unfold z at bnd
    linarith
  · have cs : c * (M*L) ≤ ε := (le_div_iff₀ (by positivity : 0 < M*L)).mp (min_le_right _ _)
    have tm : |t| ≤ c*L := ht.trans (mul_le_mul_of_nonneg_left (le_of_not_ge far) c0.le)
    have hm : 2*(2*J + 4*J*tailSum α) ≤ M := by
      unfold M
      linarith [le_abs_self (2*(2*J + 4*J*tailSum α))]
    refine (short_time (by linarith : 1 < α) hj hh hxy hA hB β t).trans ?_
    linarith [mul_le_mul_of_nonneg_right hm (abs_nonneg t),mul_le_mul_of_nonneg_left tm mp.le]

end SpinCut
end
