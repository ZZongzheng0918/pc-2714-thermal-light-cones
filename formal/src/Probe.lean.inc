open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- A uniform modular pair for an arbitrary power-law Hamiltonian. The
    commutation clause keeps the full centralizer of the real-time orbit. -/
theorem uniform_pair (α β J δ : ℝ) (ha : 1 < α) (hj : 0 ≤ J) (hd : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (n d : ℕ) (H B : SpinMatrix n d) (y : Fin n),
        IsPowerLawHamiltonian α J H → IsUnitObservable y B →
        ∃ F G : SpinMatrix n d,
          F * omega β H = omega β H * G ∧ ‖B-F‖ ≤ δ ∧ ‖G‖+‖F‖ ≤ M ∧
          ∀ Y : SpinMatrix n d, (∀ t, Commute Y (heisenberg H B t)) → Commute Y F := by
  let L := |2*J + 4*J*tailSum α| + 1
  have lp : 0 < L := by unfold L; positivity
  have hμ := moment_nonneg
  let σ := δ/(firstMoment*L+1)
  have sp : 0 < σ := by unfold σ; positivity
  let h := (β/2)/σ
  have hs : h*σ = β/2 := div_mul_cancel₀ _ sp.ne'
  refine ⟨Real.exp (h^2)+1,by linarith [Real.exp_pos (h^2)],?_⟩
  intro n d H B y hh hb
  refine ⟨smear H B σ 0,smear H B σ h,smear_pass hh.1 B _ _ _ hs,?_,?_,?_⟩
  · have hL : ‖H*B-B*H‖ ≤ L := (incident ha hj hh hb).trans (by
      unfold L
      linarith [le_abs_self (2*J + 4*J*tailSum α)])
    refine (smear_close hh.1 B sp.le).trans ?_
    have he : σ*(firstMoment*L+1) = δ := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hμ) sp.le]
  · exact add_le_add (smear_norm hh.1 hb.2.2 _ _) (by simpa using smear_norm hh.1 hb.2.2 σ 0)
  · intro Y hy
    let C : SpinMatrix n d →L[ℂ] SpinMatrix n d :=
      LinearMap.toContinuousLinearMap
        { toFun := fun V => Y*V-V*Y
          map_add' := by intro V W; rw [mul_add,add_mul,add_sub_add_comm]
          map_smul' := by intro c V; rw [mul_smul_comm,smul_mul_assoc,← smul_sub]; rfl }
    have vanish (t : ℝ) : C (pulse 0 t • heisenberg H B (σ*t)) = 0 := by
      rw [map_smul]
      change pulse 0 t • (Y * heisenberg H B (σ*t) - heisenberg H B (σ*t)*Y) = 0
      rw [(hy _).eq,sub_self,smul_zero]
    suffices C (smear H B σ 0) = 0 from sub_eq_zero.mp this
    rw [smear,map_smul,← C.integral_comp_comm (smear_int hh.1 _ _ _)]
    simp_rw [vanish,integral_zero,smul_zero]

/-- The maps S and R can include a scalar Gibbs normalization. -/
structure GibbsChart (β : ℝ) (H D : SpinMatrix n d) (K : ℝ) where
  S : SpinMatrix n d
  T : SpinMatrix n d
  R : SpinMatrix n d
  U : SpinMatrix n d
  st : S*T = 1
  ts : T*S = 1
  ru : R*U = 1
  hs : ‖S‖ ≤ K
  ht : ‖T‖ ≤ K
  hr : ‖R‖ ≤ K
  hu : ‖U‖ ≤ K
  link : omega β H = S * omega β D * R

variable {D : SpinMatrix n d} {β K : ℝ}

theorem chart_pass (C : GibbsChart β H D K) (F G : SpinMatrix n d)
    (h : F*omega β D = omega β D*G) :
    C.S*F*C.T * omega β H = omega β H * (C.U*G*C.R) := by
  rw [C.link]
  simp only [mul_assoc]
  rw [← mul_assoc C.T C.S,C.ts,one_mul,← mul_assoc C.R C.U,C.ru,one_mul,
    ← mul_assoc F (omega β D),h,mul_assoc]

theorem chart_move (C : GibbsChart β H D K) (F Y : SpinMatrix n d) (h : Commute Y F) :
    Commute (C.S*Y*C.T) (C.S*F*C.T) := by
  change C.S*Y*C.T*(C.S*F*C.T) = C.S*F*C.T*(C.S*Y*C.T)
  simp only [mul_assoc]
  rw [← mul_assoc C.T C.S,C.ts,one_mul,← mul_assoc C.T C.S,C.ts,one_mul,← mul_assoc Y F,h.eq,mul_assoc]

theorem chart_close (C : GibbsChart β H D K) (A F : SpinMatrix n d) :
    ‖A-C.S*F*C.T‖ ≤ (‖A*C.S-C.S*A‖ + K * ‖A-F‖) * K := by
  have eq : A-C.S*F*C.T = ((A*C.S-C.S*A)+C.S*(A-F))*C.T := by
    rw [mul_sub,sub_add_sub_cancel,sub_mul,mul_assoc A,C.st,mul_one]
  rw [eq]
  apply (norm_mul_le _ _).trans
  exact mul_le_mul ((norm_add_le _ _).trans (add_le_add le_rfl
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right C.hs (norm_nonneg _))))) C.ht
      (norm_nonneg _) (add_nonneg (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans C.hs) (norm_nonneg _)))

theorem chart_norm (C : GibbsChart β H D K) (F G : SpinMatrix n d) :
    ‖C.U*G*C.R‖+‖C.S*F*C.T‖ ≤ K*K*(‖G‖+‖F‖) := by
  have hk : 0 ≤ K := (norm_nonneg _).trans C.hs
  have h (L X R : SpinMatrix n d) (hl : ‖L‖ ≤ K) (hr : ‖R‖ ≤ K) :
      ‖L*X*R‖ ≤ K*K*‖X‖ := by
    apply (norm_mul_le _ _).trans
    rw [mul_right_comm K K]
    exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)))
      hr (norm_nonneg _) (by positivity)
  rw [mul_add]
  exact add_le_add (h _ _ _ C.hu C.hr) (h _ _ _ C.hs C.ht)

/-- A criterion on the *bare* left algebra. The right part X of D acts
    trivially there. The entire real-time probe orbit then does too. -/
def OnLeft (D B Y : SpinMatrix n d) : Prop :=
  ∃ X Z : SpinMatrix n d,
    D = X+Z ∧ Commute X Z ∧ Commute Z B ∧ Commute Y X ∧ Commute Y B

theorem orbit_comm {Y : SpinMatrix n d} (h : OnLeft D B Y) (t : ℝ) :
    Commute Y (heisenberg D B t) := by
  obtain ⟨X,Z,rfl,hxz,hzb,hyx,hyb⟩ := h
  rw [commute_flow hxz,fixed_flow hzb]
  exact stays hyx hyb _

def ChartEnd (C : GibbsChart β H D K) (B : SpinMatrix n d) (W : Slice n d) : Prop :=
  ∀ v ∈ W, ∃ Y : SpinMatrix n d, OnLeft D B Y ∧
    v = vec (C.S*Y*C.T * omega β H)

/-- With separately transported left and right probes the detector is
    identically zero on the dressed output slice. -/
theorem chart_kill (C : GibbsChart β H D K) {W : Slice n d}
    (out : ChartEnd C B W) (F G : SpinMatrix n d) (h : F*omega β D = omega β D*G)
    (keep : ∀ Y : SpinMatrix n d, (∀ t, Commute Y (heisenberg D B t)) → Commute Y F) :
    detect (C.S*F*C.T) (C.U*G*C.R) * project W = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp]
  obtain ⟨Y,hy,eq⟩ := out _ (project_mem W v)
  rw [eq]
  let M := C.S*Y*C.T
  let P := C.S*F*C.T
  let Q := C.U*G*C.R
  have pass : P * omega β H = omega β H * Q := chart_pass C F G h
  have move : Commute M P := chart_move C F Y (keep Y (orbit_comm hy))
  change vec (M*omega β H*Q - P*(M*omega β H)) = 0
  rw [mul_assoc,← pass,← mul_assoc,move.eq,mul_assoc,sub_self]
  rfl

theorem chart_entry (hh : H.IsHermitian) (C : GibbsChart β H D K)
    {W : Slice n d} (inside : vec (C.S*A*C.T * omega β H) ∈ W) :
    ‖(1-project W) (vec (A*omega β H))‖ ≤ ‖A*C.S-C.S*A‖*K := by
  have close := chart_close C A A
  rw [sub_self,norm_zero,mul_zero,add_zero] at close
  let z := vec (A * omega β H)
  let z' := vec (C.S*A*C.T * omega β H)
  have h : ‖z-z'‖ ≤ ‖A*C.S-C.S*A‖*K := by
    unfold z z'
    rw [← vec_sub,← sub_mul]
    exact (hv_left _ hh _).trans close
  have eq : (1-project W) z = (1-project W) (z-z') := by
    rw [map_sub,no_loss inside,sub_zero]
  change ‖(1-project W) z‖ ≤ _
  rw [eq]
  exact ((1-project W).le_opNorm _).trans ((mul_le_of_le_one_left
    (norm_nonneg _) (qn _)).trans h)

end SpinCut
end
