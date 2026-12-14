open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- A time derivative written as a commutator with the evolved observable. -/
theorem flow_deriv (Q A : SpinMatrix n d) (t : ℝ) :
    HasDerivAt (fun u : ℝ => heisenberg Q A u)
      ((Complex.I • Q)*heisenberg Q A t-heisenberg Q A t*(Complex.I • Q)) t := by
  let K := Complex.I • Q
  have h₁ : Commute K (exp (t • K)) := ((Commute.refl K).smul_right t).exp_right
  have h₂ : Commute K (exp (t • (-K))) := ((Commute.refl K).neg_right.smul_right t).exp_right
  simp only [evolve_form]
  convert rotation_deriv K A t using 1
  change K * (exp (t • K)*A*exp (t • (-K))) - exp (t • K)*A*exp (t • (-K))*K = _
  rw [← mul_assoc,← mul_assoc,h₁.eq,mul_assoc (exp (t • K)*A),← h₂.eq]
  noncomm_ring

def relative (H Q A : SpinMatrix n d) (t : ℝ) :=
  heisenberg (-H) (heisenberg Q A t) t - A

def relativeRate (H Q A : SpinMatrix n d) (t : ℝ) :=
  let X := heisenberg Q A t
  heisenberg (-H) (Complex.I • ((Q-H)*X-X*(Q-H))) t

theorem transport_algebra {R : Type} [Ring R] (U V P Q X : R) (hc : Commute P V) :
    U * ((Q+P)*X-X*(Q+P)) * V =
    (U*P*X + U*(Q*X-X*Q))*V + U*X*(V*(-P)) := by
  rw [mul_neg,← hc.eq]
  noncomm_ring

set_option maxHeartbeats 500000 in
theorem relative_deriv (H Q A : SpinMatrix n d) (t : ℝ) :
    HasDerivAt (relative H Q A) (relativeRate H Q A t) t := by
  let P := Complex.I • (-H)
  have h : Commute P (exp (t • (-P))) := ((Commute.refl P).neg_right.smul_right t).exp_right
  have hd := (((hasDerivAt_exp_smul_const P t).mul (flow_deriv Q A t)).mul
    (hasDerivAt_exp_smul_const (-P) t)).sub_const A
  have eq : relative H Q A = fun u => exp (u • P)*heisenberg Q A u*exp (u • (-P))-A := by
    funext u
    exact congrArg (fun Y => Y-A) (evolve_form (-H) (heisenberg Q A u) u)
  rw [eq]
  convert hd using 1
  unfold relativeRate
  dsimp only
  have hc : Complex.I • (Q-H) = Complex.I • Q + P := by rw [sub_eq_add_neg,smul_add]
  rw [evolve_form, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, hc]
  exact transport_algebra _ _ _ _ _ h

theorem relative_norm (hh : H.IsHermitian) (Q A : SpinMatrix n d) (t : ℝ) :
    ‖relative H Q A t‖ = ‖heisenberg H A t-heisenberg Q A t‖ := by
  have h : heisenberg (-H) (heisenberg H A t) t = A := by
    rw [← commute_flow (Commute.refl H).neg_left,neg_add_cancel,fixed_flow (Commute.zero_left _)]
  have he : relative H Q A t =
      heisenberg (-H) (heisenberg Q A t-heisenberg H A t) t := by
    unfold relative
    conv_rhs => rw [heisenberg]
    rw [mul_sub,sub_mul]
    exact congrArg (fun Y => heisenberg (-H) (heisenberg Q A t) t - Y) h.symm
  rw [he, spin_norm hh.neg, norm_sub_rev]

theorem relative_rate_norm (hh : H.IsHermitian) (Q A : SpinMatrix n d) (t : ℝ) :
    ‖relativeRate H Q A t‖ =
    ‖(H-Q)*heisenberg Q A t-heisenberg Q A t*(H-Q)‖ := by
  unfold relativeRate
  dsimp only
  rw [spin_norm hh.neg,norm_smul,Complex.norm_I,one_mul,← neg_sub H Q,
    neg_mul,mul_neg,show ∀ X Y : SpinMatrix n d, -X - -Y = -(X-Y) from fun _ _ => by abel, norm_neg]

end SpinCut
end
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

theorem integrate_layer (hh : H.IsHermitian) (Q A : SpinMatrix n d)
    (v b : ℝ)
    (rate : ∀ s, ‖relativeRate H Q A s‖ ≤ v * Real.exp (v*|s|-b)) (t : ℝ) :
    ‖heisenberg H A t-heisenberg Q A t‖ ≤ Real.exp (v*|t|-b) := by
  obtain ⟨σ,hσ,st⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * |t| = t := by
    rcases le_total 0 t with h|h
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h]⟩
    · exact ⟨-1,by norm_num,by rw [abs_of_nonpos h]; ring⟩
  let f := fun u => relative H Q A (σ*u)
  let g := fun u => σ • relativeRate H Q A (σ*u)
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    have ds : HasDerivAt (fun w : ℝ => σ*w) σ u := by
      simpa using (hasDerivAt_id' u).const_mul σ
    exact (relative_deriv H Q A (σ*u)).scomp u ds
  have init : ‖f 0‖ ≤ Real.exp (v*0-b) := by
    simp [f,relative,heisenberg]
    exact (Real.exp_pos _).le
  have env (u : ℝ) : HasDerivAt (fun s => Real.exp (v*s-b))
      (v * Real.exp (v*u-b)) u := by
    simpa [mul_comm] using (((hasDerivAt_id' u).const_mul v).sub_const b).exp
  have hb (u : ℝ) (hu : u ∈ Set.Ico 0 |t|) : ‖g u‖ ≤ v * Real.exp (v*u-b) := by
    unfold g
    rw [norm_smul,Real.norm_eq_abs,hσ,one_mul]
    simpa only [abs_mul,hσ,one_mul,abs_of_nonneg hu.1] using rate (σ*u)
  have hr : ‖f |t|‖ ≤ Real.exp (v*|t|-b) :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) init env hb ⟨abs_nonneg t,le_rfl⟩
  unfold f at hr
  rw [st,relative_norm hh] at hr
  exact hr

/-- Each new piece consists of a bounded connector D and a fresh term Y.
    Y may be arbitrarily large. It misses the existing system and the input.
    The connector misses the system from two stages earlier. -/
structure Layers (H A B : SpinMatrix n d) (K : ℝ) (m : ℕ) where
  X : ℕ → SpinMatrix n d
  D : ℕ → SpinMatrix n d
  Y : ℕ → SpinMatrix n d
  herm : ∀ j, (X j).IsHermitian
  last : X (m+1) = H
  add : ∀ j, X (j+1) = X j + D j + Y j
  bound : ∀ j, ‖D j‖ ≤ K
  fresh : ∀ j, Commute (Y j) (X j) ∧ Commute (Y j) A
  separated : ∀ j, Commute (D (j+1)) (X j) ∧ Commute (D (j+1)) A
  outside : Commute (X m) B

theorem stays {P Q : SpinMatrix n d} (h : Commute P Q) (ha : Commute P A) (t : ℝ) :
    Commute P (heisenberg Q A t) := by
  have hc := h.smul_right (Complex.I * (t:ℂ))
  exact (hc.exp_right.mul_right ha).mul_right hc.neg_right.exp_right

theorem layer_comm (D X : SpinMatrix n d) : ‖D*X-X*D‖ ≤ 2*‖D‖*‖X‖ := by
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_le D X,norm_mul_le X D]

variable {K : ℝ} {m : ℕ}

theorem connector_rate (P : Layers H A B K m) (j : ℕ) (t : ℝ) :
    ‖relativeRate (P.X (j+1)) (P.X j) A t‖ =
      ‖P.D j * heisenberg (P.X j) A t - heisenberg (P.X j) A t * P.D j‖ := by
  have eq : P.X (j+1) - P.X j = P.D j + P.Y j := by rw [P.add]; abel
  rw [relative_rate_norm (P.herm _),eq,add_mul,mul_add,
    (stays (P.fresh j).1 (P.fresh j).2 t).eq,add_sub_add_right_eq_sub]

theorem connector_step (P : Layers H A B K m) (j : ℕ) (t : ℝ) :
    ‖relativeRate (P.X (j+1+1)) (P.X (j+1)) A t‖ ≤ 2*K*
      ‖heisenberg (P.X (j+1)) A t - heisenberg (P.X j) A t‖ := by
  rw [connector_rate P]
  have hb := layer_comm (P.D (j+1)) (heisenberg (P.X (j+1)) A t - heisenberg (P.X j) A t)
  conv_lhs at hb =>
    rw [mul_sub,sub_mul,(stays (P.separated j).1 (P.separated j).2 t).eq,show ∀ X Y Z : SpinMatrix n d, X-Z-(Y-Z) = X-Y from fun _ _ _ => by abel]
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (P.bound _) (by norm_num)) (norm_nonneg _))

/-- Exponential propagation with no commutativity between adjacent connectors.
    A continuous comparison envelope avoids a discretization in time. -/
theorem layer_decay (P : Layers H A B K m) (ha : ‖A‖ = 1) {v l : ℝ}
    (hv : 2*K*Real.exp l ≤ v) (j : ℕ) (t : ℝ) :
    ‖heisenberg (P.X (j+1)) A t - heisenberg (P.X j) A t‖ ≤
      Real.exp (v*|t|-l*(j+1:ℝ)) := by
  have hk : 0 ≤ K := (norm_nonneg _).trans (P.bound 0)
  have vp : 0 ≤ v := le_trans (by positivity) hv
  have step (s b : ℝ) :
      2*K*Real.exp (v*|s|-l*b) ≤ v*Real.exp (v*|s|-l*(b+1)) := by
    calc
      _ = 2*K*Real.exp l*Real.exp (v*|s|-l*(b+1)) := by
        rw [mul_assoc (2*K),← Real.exp_add]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le
  induction j generalizing t with
  | zero =>
    refine integrate_layer (P.herm _) _ _ _ _ ?_ t
    intro s
    rw [connector_rate P]
    apply (layer_comm _ _).trans
    rw [spin_norm (P.herm _),ha,mul_one]
    have h1 : 1 ≤ Real.exp (v*|s|-l*(↑(0:ℕ):ℝ)) :=
      Real.one_le_exp_iff.mpr (by simp only [Nat.cast_zero,mul_zero,sub_zero]; positivity)
    exact (mul_le_mul_of_nonneg_left (P.bound _) (by norm_num : (0:ℝ) ≤ 2)).trans
      ((le_mul_of_one_le_right (by positivity) h1).trans (step s _))
  | succ j ih =>
    refine integrate_layer (P.herm _) _ _ _ _ ?_ t
    intro s
    rw [Nat.cast_succ]
    exact (connector_step P j s).trans
      ((mul_le_mul_of_nonneg_left (ih s) (by positivity)).trans (step s _))

theorem layer_thermal (P : Layers H A B K m) (hh : H.IsHermitian)
    (ha : ‖A‖ = 1) (hb : ‖B‖ = 1) (hab : Commute A B)
    (β : ℝ) {v l : ℝ} (hv : 2*K*Real.exp l ≤ v) (t : ℝ) :
    thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤
      2 * Real.exp (v*|t|-l*(m+1:ℝ)) := by
  apply (thermal_le β hh _).trans
  have hc := (stays P.outside.symm hab.symm t).symm
  have h := layer_decay P ha hv m t
  rw [P.last] at h
  have hend := comm_estimate (heisenberg H A t - heisenberg (P.X m) A t) B hb
  rw [sub_mul,mul_sub,hc.eq,show ∀ X Y Z : SpinMatrix n d, X-Z-(Y-Z)=X-Y
      from fun _ _ _ => by abel] at hend
  exact hend.trans (mul_le_mul_of_nonneg_left h (by norm_num))

/-- A path certificate in the original matrix space. Existence can be
    checked using only locality, norms and finite sums. -/
def HasLayers (H : SpinMatrix n d) (K : ℝ) (x y : Fin n) (A B : SpinMatrix n d) : Prop :=
  ∃ m : ℕ, siteDistance x y ≤ (m:ℝ)+1 ∧ Nonempty (Layers H A B K m)

theorem layered_window (d : ℕ) (α β J K ε : ℝ) (hk : 0 ≤ K) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B → HasLayers H K x y A B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  let l := 1+|Real.log (ε/2)|
  let v := 2*K*Real.exp l+1
  have vp : 0 < v := by unfold v; positivity
  have hv : 2*K*Real.exp l ≤ v := by unfold v; linarith
  refine ⟨1/v,by positivity,?_⟩
  intro n H hh x y hxy A B ha hb extra t ht
  obtain ⟨m,hm,⟨P⟩⟩ := extra
  have hs : v*|t| ≤ (m:ℝ)+1 := by
    apply le_trans (mul_le_mul_of_nonneg_left ht vp.le)
    rw [← mul_assoc,one_div,mul_inv_cancel₀ (ne_of_gt vp),one_mul]
    exact hm
  apply (layer_thermal P hh.1 ha.2.2 hb.2.2 (different_sites hxy ha hb) β hv t).trans
  have hx : v*|t|-l*(m+1:ℝ) ≤ Real.log (ε/2) := by
    unfold l
    nlinarith [neg_le_abs (Real.log (ε/2)),show 0 ≤ |Real.log (ε/2)| * (m:ℝ) by positivity]
  have bound := Real.exp_le_exp.mpr hx
  rw [Real.exp_log (by positivity)] at bound
  linarith

end SpinCut
end
