open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- A ramp with two plateaux. Tiny tails and saturated cuts contribute no
    further change as long as they stay on their respective plateaux. -/
def threshold (δ q : ℝ) := δ * Real.smoothTransition ((q-δ^2)/(3*δ^2))

def ramp (δ w : ℝ) := threshold δ (w^2)

def contact (V : ℕ → Slice n d) (k : ℕ) (z : HS n d) :=
  ‖(1-project (V k)) z‖

def score (V : ℕ → Slice n d) (m : ℕ) (δ : ℝ) (z : HS n d) :=
  ∑ k ∈ Finset.range m, ramp δ (contact V (m+k) z)

theorem score_initial {V : ℕ → Slice n d} {m : ℕ} {δ : ℝ} {z : HS n d}
    (small : ∀ k < m, contact V (m+k) z ≤ δ) :
    score V m δ z = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have lo : 0 ≤ contact V (m+k) z := norm_nonneg _
  have h := pow_le_pow_left₀ lo (small k (Finset.mem_range.mp hk)) 2
  unfold ramp threshold
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)),mul_zero]

theorem unsaturated {V : ℕ → Slice n d} {m : ℕ} {δ : ℝ} {z : HS n d}
    (hd : 0 < δ) (bd : score V m δ z < m * δ) : ∃ k < m, contact V (m+k) z < 2*δ := by
  by_contra! h
  have e : score V m δ z = m * δ := by
    unfold score
    have q : ∀ k ∈ Finset.range m, ramp δ (contact V (m+k) z) = δ :=
      fun k hk => by
        unfold ramp threshold
        have a := pow_le_pow_left₀ (by positivity) (h k (Finset.mem_range.mp hk)) 2
        rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr
          (by linarith)),mul_one]
    rw [Finset.sum_congr rfl q]
    simp
  exact bd.ne e

theorem sum_drift {F : ℝ → ℝ} {R C : ℝ} (hp : 0 ≤ C) (h₀ : F 0 = 0)
    (step : ∀ t u : ℝ, |t| ≤ R → |u| ≤ 1 → F (t+u) ≤ F t + C)
    (t : ℝ) (ht : |t| ≤ R) : F t ≤ (|t|+1)*C := by
  let N := ⌊|t|⌋₊+1
  have hn : |t| < (N:ℝ) := by simpa [N] using Nat.lt_floor_add_one |t|
  have np : 0 < (N:ℝ) := (abs_nonneg _).trans_lt hn
  let u := t/(N:ℝ)
  have eq : (N:ℝ)*u = t := mul_div_cancel₀ _ np.ne'
  have hu : |u| ≤ 1 := by
    rw [show u = _ from (rfl : u = t/(N:ℝ)),abs_div,abs_of_pos np]
    exact (div_le_one np).mpr hn.le
  have aux (k : ℕ) (hk : k ≤ N) : F ((k:ℝ)*u) ≤ k*C := by
    induction k with
    | zero => simp [h₀]
    | succ k ih =>
      have kl : k ≤ N := (Nat.le_succ k).trans hk
      have a : |(k:ℝ)*u| ≤ R := by
        apply le_trans _ ht
        calc
          _ = (k:ℝ)*|u| := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ (N:ℝ)*|u| := mul_le_mul_of_nonneg_right (by exact_mod_cast kl) (abs_nonneg _)
          _ = |t| := by rw [← eq,abs_mul,abs_of_pos np]
      push_cast
      rw [add_mul,one_mul,add_mul,one_mul]
      exact (step _ _ a hu).trans (add_le_add_left (ih kl) _)
  have q := aux N le_rfl
  rw [eq] at q
  refine q.trans (mul_le_mul_of_nonneg_right ?_ hp)
  unfold N
  push_cast
  linarith [Nat.floor_le (abs_nonneg t)]

/-- A signed change of a bounded score, tested only along true one-site
    trajectories. There is no worst-case quantifier over the cut subspace. -/
def DriftInput (d : ℕ) {α β J : ℝ} (ha : 2 < α) (hb : 0 < β) (hj : 0 ≤ J) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
  ∃ P : Bonds α J H, ∀ x y : Fin n, x ≠ y → ∀ A : SpinMatrix n d, IsUnitObservable x A →
    let V := segments (chartFamily ha hb hj P x y)
    let r := siteDistance x y
    let m := ⌊r/4⌋₊
    let F := fun t => score V m δ (action H t (vec (A*omega β H)))
    ∀ t u : ℝ, |t| ≤ r → |u| ≤ 1 → F (t+u) ≤ F t + C

theorem read_contact {β M : ℝ} (hh : H.IsHermitian) (ha : A.IsHermitian)
    (hb : B.IsHermitian) (hu : ‖A‖ = 1) (F G : SpinMatrix n d)
    (pass : F * omega β H = omega β H * G) (size : ‖G‖+‖F‖ ≤ M)
    (V : ℕ → Slice n d) (k : ℕ) (kill : detect F G * project (V k) = 0) (t : ℝ) :
    thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤
      M * contact V k (action H t (vec (A*omega β H))) + 2*‖B-F‖ := by
  let z := action H t (vec (A*omega β H))
  have eq : detect F G z = detect F G ((1 - project (V k)) z) := by
    rw [← mul_apply_eq_comp (detect F G) (1 - project (V k)),mul_sub,mul_one,kill,sub_zero]
  refine (readout β hh ha hb hu t F G pass).trans (add_le_add ?_ le_rfl)
  change ‖detect F G z‖ ≤ _
  rw [eq]
  exact ((detect F G).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((detect_norm F G).trans size) (norm_nonneg _))

theorem drift_scale {R C δ r t : ℝ} (_rp : 0 < R) (cp : 0 < C) (dp : 0 < δ)
    (far : max (4*(R+1)) (16*C/δ+8) ≤ r)
    (ht : |t| ≤ δ/(16*C)*r) :
    R ≤ (⌊r/4⌋₊ : ℝ) ∧ (|t|+1)*C < (⌊r/4⌋₊ : ℝ)*δ := by
  obtain ⟨a,b⟩ := max_le_iff.mp far
  have q := Nat.lt_floor_add_one (r/4)
  refine ⟨by linarith,?_⟩
  have h₁ : 16*C ≤ (r-8)*δ := (div_le_iff₀ dp).mp (by linarith)
  have h₂ : |t| * (16*C) ≤ δ*r := by
    rw [div_mul_eq_mul_div] at ht
    exact (le_div_iff₀ (by positivity)).mp ht
  linarith [mul_lt_mul_of_pos_right q dp]

set_option maxHeartbeats 600000 in
theorem upper_of_drift (d : ℕ) (α β J ε : ℝ) (ha : 2 < α) (hb : 0 < β)
    (hj : 0 ≤ J) (he : 0 < ε) (drift : DriftInput d ha hb hj) :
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
  obtain ⟨C,hc,test⟩ := drift δ dp
  have cp : 0 < C := by linarith
  let L := max (4*(R+1)) (16*C/δ+8)
  have lp : 0 < L := by unfold L; positivity
  let M := |2*(2*J + 4*J*tailSum α)| + 1
  have mp : 0 < M := by unfold M; positivity
  let c := min (min 1 (δ/(16*C))) (ε/(M*L))
  have c0 : 0 < c := by unfold c; positivity
  refine ⟨c,c0,?_⟩
  intro n H hh x y hxy A B hA hB t ht
  let r := siteDistance x y
  change |t| ≤ c*r at ht
  by_cases far : L ≤ r
  · have rr : 0 < r := lp.trans_le far
    have ht₁ : |t| ≤ r := ht.trans (mul_le_of_le_one_left rr.le
      ((min_le_left _ _).trans (min_le_left _ _)))
    have ht₂ : |t| ≤ δ/(16*C)*r := ht.trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) rr.le)
    let m := ⌊r/4⌋₊
    obtain ⟨low,cap⟩ := drift_scale rp cp dp far ht₂
    obtain ⟨P,hP⟩ := test n H hh
    let U := chartFamily ha hb hj P x y
    let V := segments U
    let z := vec (A*omega β H)
    let F := fun t => score V m δ (action H t z)
    have init : F 0 = 0 := by
      unfold F
      rw [action_zero,one_apply_eq_self]
      apply score_initial
      intro k _
      obtain ⟨hx,rx⟩ := first_probe x y (m+k)
        (show R ≤ ((m+k:ℕ):ℝ) by push_cast; exact low.trans (le_add_of_nonneg_right (by positivity)))
      have q := near n d H A P _ x β _ (U.path (m+k)) (right_straight _ _ _) rx hA
      exact (chart_entry hh.1 (U.chart (m+k)) (fiber_start _ hx hA)).trans
        ((le_div_iff₀ kp).mp (q.trans (min_le_left _ _)))
    have h := sum_drift cp.le init (hP x y hxy A hA) t ht₁
    obtain ⟨k,hk',small⟩ := unsaturated (V:=V) (m:=m) (δ:=δ) (z:=action H t z) dp (h.trans_lt cap)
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
