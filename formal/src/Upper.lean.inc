open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- Missing finite-temperature spatial estimates, stated before long-time
    iteration. The parameter u indexes cuts from x toward y. Only the scale
    of gaps matters, and it is harmless to keep the extreme cuts constant
    outside the physical chain if they are zero on the left and full on the right. -/
def SpatialInput (d : ℕ) (α β J : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 1 ≤ K ∧
    ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
    ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
    IsUnitObservable x A → IsUnitObservable y B →
    ∃ (W : ℝ → Slice n d) (F G : SpinMatrix n d),
      (∀ a b t : ℝ, a < b → |t| ≤ 1 →
        ‖(1-project (W b))*action H t*project (W a)‖ ≤
          K * (1/(b-a))^(α-3/2)) ∧
      ‖(1-project (W 0)) (vec (A*omega β H))‖ ≤ K / siteDistance x y ∧
      F * omega β H = omega β H * G ∧
      ‖B-F‖ ≤ δ ∧ ‖G‖+‖F‖ ≤ K ∧
      ‖detect F G * project (W (siteDistance x y/2))‖ ≤ K / siteDistance x y

/-- From the explicitly stated spatial estimates to the exact observable
    conclusion. All constants are chosen before the system size and probes. -/
theorem upper_of_spatial (d : ℕ) (α β J ε : ℝ) (hα : 5/2 < α)
    (hj : 0 ≤ J) (he : 0 < ε) (spatial : SpatialInput d α β J) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  obtain ⟨K,hK,localize⟩ := spatial (ε/8) (by positivity)
  have k0 : 0 < K := by linarith
  let η := ε/(8*K)
  have pos : 0 < η := by unfold η; positivity
  obtain ⟨L,hL,travel⟩ := ThermalCut.ballistic K (α-3/2) η k0.le (by linarith) pos
  have l0 : 0 < L := by linarith
  let R := max (4*L) (K/η)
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
    have rk : K/η ≤ r := (le_max_right _ _).trans far
    have loss : K/r ≤ η := (div_le_iff₀ rr).mpr (by linarith [(div_le_iff₀ pos).mp rk])
    have tc : c * (8*L) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 8*L)).mp (min_le_left _ _)
    have window : L*(1+2*|t|) ≤ r/2 - 0 := by
      linarith [mul_le_mul_of_nonneg_right tc rr.le, mul_le_mul_of_nonneg_left ht l0.le]
    obtain ⟨W,F,G,step,ent,pass,approx,gb,ext⟩ := localize n H hh x y hxy A B ha hb
    let X : ThermalCut.Cuts (HS n d) K (α-3/2) :=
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
    have bnd := detect_bound k0.le (detect F G) (action H t) (project (W 0))
      (project (W (r/2))) (vec (A*omega β H)) ((detect_norm F G).trans gb)
      (action_norm hh.1 t) (qn _) init (ent.trans loss) (ext.trans loss) tr
    have ident : η * (8*K) = ε := div_mul_cancel₀ _ (by positivity)
    refine (readout β hh.1 ha.2.1 hb.2.1 ha.2.2 t F G pass).trans ?_
    linarith [mul_le_mul_of_nonneg_right hK pos.le]
  · have cs : c * (M*R) ≤ ε := (le_div_iff₀ (by positivity : 0 < M*R)).mp (min_le_right _ _)
    have tm : |t| ≤ c*R := ht.trans (mul_le_mul_of_nonneg_left (le_of_not_ge far) c0.le)
    have hm : 2*(2*J + 4*J*tailSum α) ≤ M := by
      unfold M
      linarith [le_abs_self (2*(2*J + 4*J*tailSum α))]
    refine (short_time (by linarith : 1 < α) hj hh hxy ha hb β t).trans ?_
    linarith [mul_le_mul_of_nonneg_right hm (abs_nonneg t), mul_le_mul_of_nonneg_left tm m0.le]

end SpinCut
end
