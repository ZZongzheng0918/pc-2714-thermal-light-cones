open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- The left algebra is described by commutation with right-supported
    operators. No tensor-product reindexing enters the statement. -/
def Away (R : Finset (Fin n)) (Y : SpinMatrix n d) : Prop :=
  ∀ T ⊆ R, ∀ P : SpinMatrix n d, SupportedOn T P → Commute Y P

def Within (R : Finset (Fin n)) (X : SpinMatrix n d) : Prop :=
  ∀ Y : SpinMatrix n d, Away R Y → Commute Y X

theorem away_of_disjoint {T R : Finset (Fin n)} (h : Disjoint T R)
    (ha : SupportedOn T A) : Away R A :=
  fun _ hl _ ho => disjoint_comm ha ho (Disjoint.mono_right hl h)

theorem within_of_subset {T R : Finset (Fin n)} (h : T ⊆ R)
    (ha : SupportedOn T A) : Within R A :=
  fun _ hy => hy _ h _ ha

/-- A decoupled Hamiltonian for a given cut. -/
structure Decoupled (n d : ℕ) (R : Finset (Fin n)) (α J : ℝ) where
  D : SpinMatrix n d
  L : SpinMatrix n d
  X : SpinMatrix n d
  split : D = X+L
  power : IsPowerLawHamiltonian α J D
  left : Away R L
  right : Within R X

variable {α β J K : ℝ} {R : Finset (Fin n)}

theorem bare_orbit (E : Decoupled n d R α J) {Y : SpinMatrix n d}
    (hy : Away R Y) (hb : Within R B) : OnLeft E.D B Y :=
  ⟨E.X,E.L,E.split,(E.right _ E.left).symm,hb _ E.left,E.right _ hy,hb _ hy⟩

/-- The unfiltered subspace attached to a multiplicative Gibbs transport. -/
def fiber {D : SpinMatrix n d} (C : GibbsChart β H D K) (R : Finset (Fin n)) :
    Slice n d where
  carrier := {v | ∃ Y : SpinMatrix n d, Away R Y ∧ v = vec (C.S*Y*C.T*omega β H)}
  zero_mem' := by
    refine ⟨0,fun _ _ _ _ => Commute.zero_left _,?_⟩
    rw [mul_zero,zero_mul,zero_mul]
    rfl
  add_mem' := by
    rintro _ _ ⟨Y,hy,rfl⟩ ⟨Z,hz,rfl⟩
    refine ⟨Y+Z,fun T t P p => (hy T t P p).add_left (hz T t P p),?_⟩
    rw [mul_add,add_mul,add_mul]
    rfl
  smul_mem' := by
    rintro c _ ⟨Y,hy,rfl⟩
    refine ⟨c • Y,fun T t P p => (hy T t P p).smul_left c,?_⟩
    rw [mul_smul_comm,smul_mul_assoc,smul_mul_assoc]
    rfl

theorem fiber_start {D : SpinMatrix n d} (C : GibbsChart β H D K)
    {x : Fin n} (hx : x ∉ R) (ha : IsUnitObservable x A) :
    vec (C.S*A*C.T*omega β H) ∈ fiber C R :=
  ⟨A,away_of_disjoint (by simp [hx]) ha.1,rfl⟩

theorem fiber_end (E : Decoupled n d R α J) (C : GibbsChart β H E.D K)
    {y : Fin n} (hy : y ∈ R) (hb : IsUnitObservable y B) :
    ChartEnd C B (fiber C R) := by
  rintro _ ⟨Y,hY,rfl⟩
  exact ⟨Y,bare_orbit E hY (within_of_subset (by simpa using hy) hb.1),rfl⟩

/-- Choose a filtered pair for an entire class of cuts. K is chosen
    before the accuracy δ and the norm bound M before the volume. -/
theorem filtered_fiber (α β J K δ : ℝ) (ha : 1 < α) (hj : 0 ≤ J)
    (hk : 1 ≤ K) (hd : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (n d : ℕ) (H B : SpinMatrix n d) (y : Fin n) (R : Finset (Fin n))
        (E : Decoupled n d R α J) (C : GibbsChart β H E.D K),
        IsUnitObservable y B → y ∈ R → ‖B*C.S-C.S*B‖ ≤ δ/(2*K) →
        ∃ F G : SpinMatrix n d, F*omega β H = omega β H*G ∧
          ‖B-F‖ ≤ δ ∧ ‖G‖+‖F‖ ≤ M ∧ detect F G * project (fiber C R) = 0 := by
  have kp : 0 < K := by linarith
  obtain ⟨M,hm,choose⟩ := uniform_pair α β J (δ/(2*K*K)) ha hj (by positivity)
  refine ⟨K*K*M,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk hk) hm,?_⟩
  intro n d H B y R E C hb hy near
  obtain ⟨F,G,pass,app,size,move⟩ := choose n d E.D B y E.power hb
  refine ⟨C.S*F*C.T,C.U*G*C.R,chart_pass C F G pass,?_,
    (chart_norm C F G).trans (mul_le_mul_of_nonneg_left size (by positivity)),
    chart_kill C (fiber_end E C hy hb) F G pass move⟩
  apply (chart_close C B F).trans
  refine (mul_le_mul_of_nonneg_right (add_le_add near
    (mul_le_mul_of_nonneg_left app kp.le)) kp.le).trans ?_
  exact le_of_eq (by field_simp; ring)

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- The only dynamical input is at unit time. The two endpoint
    commutators are allowed to vanish at any uniform rate. -/
def BarePropagationAt (d : ℕ) (α β J s : ℝ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ ζ : ℝ, 0 < ζ →
    ∃ C R₀ : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
    ∀ (x y : Fin n), x ≠ y → R₀ ≤ siteDistance x y → ∀ (A B : SpinMatrix n d),
    IsUnitObservable x A → IsUnitObservable y B →
    ∃ (W : ℝ → Slice n d),
      (∀ a b t : ℝ, a < b → |t| ≤ 1 →
        ‖(1-project (W b))*action H t*project (W a)‖ ≤ C * (1/(b-a))^s) ∧
      (∃ (R : Finset (Fin n)) (D : SpinMatrix n d) (P : GibbsChart β H D K),
        x ∉ R ∧ W 0 = fiber P R ∧ ‖A*P.S-P.S*A‖ ≤ ζ) ∧
      (∃ (R : Finset (Fin n)) (E : Decoupled n d R α J) (P : GibbsChart β H E.D K),
        y ∈ R ∧ W (siteDistance x y/2) = fiber P R ∧ ‖B*P.S-P.S*B‖ ≤ ζ)

theorem upper_of_bare_at (d : ℕ) (α β J ε s : ℝ) (hα : 2 < α) (hs : 1 < s)
    (hj : 0 ≤ J) (he : 0 < ε) (bare : BarePropagationAt d α β J s) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  obtain ⟨K,hK,get⟩ := bare
  have k0 : 0 < K := by linarith
  obtain ⟨N,hN,probe⟩ := filtered_fiber α β J K (ε/8) (by linarith) hj hK (by positivity)
  have n0 : 0 < N := by linarith
  let η := ε/(8*N)
  have pos : 0 < η := by unfold η; positivity
  let ζ := min (η/K) ((ε/8)/(2*K))
  have zp : 0 < ζ := by unfold ζ; positivity
  obtain ⟨C,R₀,hC,localize⟩ := get ζ zp
  obtain ⟨L,hL,travel⟩ := ThermalCut.ballistic C s η hC hs pos
  have l0 : 0 < L := by linarith
  let R := max (4*L) R₀
  have r0 : 0 < R := by unfold R; positivity
  let M := |2*(2*J + 4*J*tailSum α)| + 1
  have m0 : 0 < M := by unfold M; positivity
  let c := min (1/(8*L)) (ε/(M*R))
  have c0 : 0 < c := by unfold c; positivity
  refine ⟨c,c0,?_⟩
  intro n H hh x y hxy A B ha hb t ht
  let r := siteDistance x y
  change |t| ≤ c*r at ht
  by_cases far : R ≤ r
  · have rr : 0 < r := r0.trans_le far
    have rl : 4*L ≤ r := (le_max_left _ _).trans far
    have rk : R₀ ≤ r := (le_max_right _ _).trans far
    have tc : c * (8*L) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 8*L)).mp (min_le_left _ _)
    have window : L*(1+2*|t|) ≤ r/2 - 0 := by
      linarith [mul_le_mul_of_nonneg_right tc rr.le, mul_le_mul_of_nonneg_left ht l0.le]
    obtain ⟨W,step,⟨I,D,P,hx,eq₁,start⟩,⟨O,E,Q,hy,eq₂,stop⟩⟩ :=
      localize n H hh x y hxy rk A B ha hb
    have ent : ‖(1-project (W 0)) (vec (A*omega β H))‖ ≤ η := by
      rw [eq₁]
      exact (chart_entry hh.1 P (fiber_start P hx ha)).trans
        ((le_div_iff₀ k0).mp (start.trans (min_le_left _ _)))
    obtain ⟨F,G,pass,approx,gb,kill⟩ :=
      probe n d H B y O E Q hb hy (stop.trans (min_le_right _ _))
    have ext : ‖detect F G * project (W (r/2))‖ ≤ η := by
      unfold r
      rw [eq₂,kill,norm_zero]
      exact pos.le
    let X : ThermalCut.Cuts (HS n d) C s :=
      { P := fun u => project (W u)
        U := action H
        pn := fun u => pn _
        qn := fun u => qn _
        un := action_norm hh.1
        zero := action_zero H
        half := action_half H
        step := step }
    have tr := travel X 0 (r/2) t window
    have init : ‖vec (A*omega β H)‖ ≤ 1 := (hv_left β hh.1 A).trans ha.2.2.le
    have bnd := detect_bound n0.le (detect F G) (action H t) (project (W 0))
      (project (W (r/2))) (vec (A*omega β H)) ((detect_norm F G).trans gb)
      (action_norm hh.1 t) (qn _) init ent ext tr
    have ident : η * (8*N) = ε := div_mul_cancel₀ _ (by positivity)
    refine (readout β hh.1 ha.2.1 hb.2.1 ha.2.2 t F G pass).trans ?_
    linarith [mul_le_mul_of_nonneg_right hN pos.le]
  · have cs : c * (M*R) ≤ ε := (le_div_iff₀ (by positivity : 0 < M*R)).mp (min_le_right _ _)
    have tm : |t| ≤ c*R := ht.trans (mul_le_mul_of_nonneg_left (le_of_not_ge far) c0.le)
    have hm : 2*(2*J + 4*J*tailSum α) ≤ M := by
      unfold M
      linarith [le_abs_self (2*(2*J + 4*J*tailSum α))]
    refine (short_time (by linarith : 1 < α) hj hh hxy ha hb β t).trans ?_
    linarith [mul_le_mul_of_nonneg_right hm (abs_nonneg t), mul_le_mul_of_nonneg_left tm m0.le]

abbrev BarePropagation (d : ℕ) (α β J : ℝ) := BarePropagationAt d α β J (α-3/2)

theorem upper_of_bare (d : ℕ) (α β J ε : ℝ) (hα : 5/2 < α)
    (hj : 0 ≤ J) (he : 0 < ε) (bare : BarePropagation d α β J) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  exact upper_of_bare_at d α β J ε (α-3/2) (by linarith) (by linarith) hj he bare

end SpinCut
end