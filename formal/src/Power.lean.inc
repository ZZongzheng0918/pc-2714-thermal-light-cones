open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

theorem series_nonneg (α : ℝ) : 0 ≤ edgeSeries α :=
  tsum_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Balance the truncation error and the propagation term. The buffer
    count grows linearly in time and the width as (1+|t|)^(2/s). -/
theorem mesh_scales (C v s ε : ℝ) (hc : 0 ≤ C) (hs : 0 < s) (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, ∃ m w : ℕ, 0 < w ∧
      (m:ℝ)*w ≤ L*(1+|t|)^(1+2/s) ∧
      4*((m:ℝ)+1)*(C*(w:ℝ)^(-s))*|t| +
        2*Real.exp (v*|t|-((m:ℝ)+1)) ≤ ε := by
  let b := |v| + |Real.log (ε/4)| + 1
  let D := 1 + 8*(b+2)*C/ε
  let a := D^(1/s)
  have bp : 0 < b := by unfold b; positivity
  have dp : 0 < D := by unfold D; positivity
  have ap : 0 < a := by unfold a; positivity
  have ad : a ^ s = D := by
    unfold a
    rw [← Real.rpow_mul dp.le,div_mul_cancel₀ _ hs.ne',Real.rpow_one]
  have cd : 4*(b+2)*C/D ≤ ε/2 := by
    have h : (D-1)*ε = 8*(b+2)*C := by
      unfold D
      rw [add_comm,add_sub_cancel_right,div_mul_cancel₀ _ he.ne']
    exact (div_le_iff₀ dp).mpr (by linarith)
  refine ⟨(b+2)*(a+1),by positivity,?_⟩
  intro t
  let u := 1+|t|
  have hu : 1 ≤ u := le_add_of_nonneg_right (abs_nonneg _)
  have up : 0 < u := zero_lt_one.trans_le hu
  let m := ⌈b*u⌉₊
  let w := ⌈a*u^(2/s)⌉₊
  have ml : b*u ≤ (m:ℝ) := Nat.le_ceil _
  have wl : a*u^(2/s) ≤ (w:ℝ) := Nat.le_ceil _
  have wpos : 0 < (w:ℝ) := lt_of_lt_of_le (by positivity) wl
  have mh : (m:ℝ)+1 ≤ (b+2)*u := by
    have e : (m:ℝ) < b*u+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have wh : (w:ℝ) ≤ (a+1)*u^(2/s) := by
    have e : (w:ℝ) < a*u^(2/s)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [Real.one_le_rpow hu (by positivity : 0 ≤ 2/s)]
  refine ⟨m,w,by exact_mod_cast wpos,?_,?_⟩
  · change (m:ℝ)*w ≤ (b+2)*(a+1)*u^(1+2/s)
    rw [Real.rpow_add up,Real.rpow_one]
    apply (mul_le_mul (by linarith : (m:ℝ) ≤ (b+2)*u) wh wpos.le (by positivity)).trans
    exact le_of_eq (by ring)
  · have fast : 2*Real.exp (v*|t|-((m:ℝ)+1)) ≤ ε/2 := by
      have arg : v*|t|-((m:ℝ)+1) ≤ Real.log (ε/4) := by
        unfold b u at ml
        linarith [mul_le_mul_of_nonneg_right (le_abs_self v) (abs_nonneg t),
          neg_le_abs (Real.log (ε/4)),abs_nonneg v,abs_nonneg t,
          mul_nonneg (abs_nonneg (Real.log (ε/4))) (abs_nonneg t)]
      have h := Real.exp_le_exp.mpr arg
      rw [Real.exp_log (by positivity)] at h
      linarith
    have width : (w:ℝ)^(-s) ≤ (D*u^2)⁻¹ := by
      have h := Real.rpow_le_rpow (by positivity) wl hs.le
      rw [Real.mul_rpow ap.le (by positivity),ad,← Real.rpow_mul up.le,
        div_mul_cancel₀ _ hs.ne',Real.rpow_two] at h
      rw [Real.rpow_neg wpos.le]
      exact inv_anti₀ (by positivity) h
    have slow : 4*((m:ℝ)+1)*(C*(w:ℝ)^(-s))*|t| ≤ ε/2 := by
      apply le_trans _ cd
      have ht : |t| ≤ u := by unfold u; linarith
      apply (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left mh (by norm_num : (0:ℝ) ≤ 4))
        (mul_le_mul_of_nonneg_left width hc) (by positivity) (by positivity)) ht
        (abs_nonneg _) (by positivity)).trans
      exact le_of_eq (by field_simp)
    linarith

theorem window_scale (L M q ε : ℝ) (hl : 0 < L) (hm : 0 < M)
    (hq : 0 < q) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ r t : ℝ, 0 < r → |t| ≤ c*r^(1/q) →
      M*|t| ≤ ε ∨ L*(1+|t|)^q < r := by
  let b := 1+M/ε
  let a := (L+1)⁻¹
  have bp : 0 < b := by unfold b; positivity
  have ap : 0 < a := by unfold a; positivity
  refine ⟨a^(1/q)/b,by positivity,?_⟩
  intro r t hr ht
  by_cases early : M*|t| ≤ ε
  · exact Or.inl early
  right
  have first : 1+|t| ≤ b*|t| := by
    have h : 1 ≤ M/ε*|t| := by
      rw [div_mul_eq_mul_div]
      exact (one_le_div he).mpr (le_of_not_ge early)
    unfold b
    linarith
  have second : b*|t| ≤ (a*r)^(1/q) := by
    apply (mul_le_mul_of_nonneg_left ht bp.le).trans
    rw [← mul_assoc,mul_div_cancel₀ _ bp.ne',Real.mul_rpow ap.le hr.le]
  have step := Real.rpow_le_rpow (by positivity) (first.trans second) hq.le
  rw [← Real.rpow_mul (by positivity : 0 ≤ a*r),div_mul_cancel₀ _ hq.ne',Real.rpow_one] at step
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left step hl.le)
  rw [← mul_assoc]
  exact mul_lt_of_lt_one_left hr (by
    unfold a
    rw [← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (by linarith))

/-- Polynomial time windows for *all* registered Hamiltonians. The exponent
    is (α-γ)/(α-γ+2), for any fixed 2 < γ < α. -/
theorem power_window (d : ℕ) (α β J ε γ : ℝ) (hg : 2 < γ)
    (hga : γ < α) (hj : 0 ≤ J) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y ^ ((α-γ)/(α-γ+2)) →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  let v := 4*(J*edgeSeries α)*Real.exp 1
  have hp : 0 < α-γ := by linarith
  obtain ⟨L,hl,scale⟩ := mesh_scales (J*edgeSeries γ) v (α-γ) ε
    (mul_nonneg hj (series_nonneg _)) hp he
  let M := |2*(2*J + 4*J*tailSum α)| + 1
  have mp : 0 < M := by unfold M; positivity
  obtain ⟨c,hc,which⟩ := window_scale L M (1+2/(α-γ)) ε hl mp (by positivity) he
  refine ⟨c,hc,?_⟩
  intro n H hh x y hxy A B ha hb t ht
  have hr : 0 < siteDistance x y := lt_of_lt_of_le zero_lt_one (dist_ge_one hxy)
  have hq : 1/(1+2/(α-γ)) = (α-γ)/(α-γ+2) := by
    have hz : 0 < α-γ+2 := by positivity
    field_simp
  rw [← hq] at ht
  rcases which _ _ hr ht with early|late
  · have hm : 2*(2*J + 4*J*tailSum α) ≤ M := by
      unfold M
      linarith [le_abs_self (2*(2*J + 4*J*tailSum α))]
    exact (short_time (by linarith : 1 < α) hj hh hxy ha hb β t).trans
      ((mul_le_mul_of_nonneg_right hm (abs_nonneg t)).trans early)
  · obtain ⟨m,w,hw,hgap,hbnd⟩ := scale t
    have h := thermal_mesh hw hg hga.le hj hh ha hb (hgap.trans_lt late) β t
    rw [neg_sub, mul_right_comm J (edgeSeries γ)] at hbnd
    exact h.trans hbnd

end SpinCut
end
