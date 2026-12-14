open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- Composition at two different times. -/
theorem action_plus (H : SpinMatrix n d) (u v : ℝ) :
    action H (u+v) = action H u * action H v := by
  have he : rot H (u+v) = rot H u * rot H v := by
    unfold rot
    rw [← Matrix.exp_add_of_commute _ _
      (((Commute.refl _).smul_left u).smul_right v),← add_smul]
  apply ContinuousLinearMap.ext
  intro z
  rw [← vm z,mul_apply_eq_comp,action_vec,action_vec,action_vec,he,conjTranspose_mul]
  simp only [mul_assoc]

def leak (H : SpinMatrix n d) (V : ℕ → Slice n d) (i j : ℕ) (t : ℝ) :=
  (1 - project (V j)) * action H t * project (V i)

theorem leak_split (hh : H.IsHermitian) (V : ℕ → Slice n d) (i j k : ℕ)
    (z : HS n d) (hz : ‖z‖ = 1) (φ : HS n d →L[ℂ] ℂ) (hp : ‖φ‖ ≤ 1) (t u : ℝ) :
    ‖φ (leak H V i j t z)‖ ≤
      ‖leak H V i k u z‖ + ‖φ.comp (leak H V k j (t-u))‖ := by
  let A := action H u * project (V i)
  let B := (1 - project (V j)) * action H (t-u)
  have a : ‖A‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (action_norm hh _)).trans (pn _))
  have b : ‖B‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (qn _)).trans (action_norm hh _))
  have eq : leak H V i j t = B * leak H V i k u + leak H V k j (t-u) * A := by
    have e : action H t = action H (t-u) * action H u := by
      rw [← action_plus,sub_add_cancel]
    unfold leak B A
    rw [e]
    simp only [mul_assoc]
    rw [sub_mul (1 : Act n d) (project (V k)),one_mul,mul_sub,mul_sub,sub_add_cancel]
  rw [eq,_root_.add_apply,map_add,mul_apply_eq_comp,mul_apply_eq_comp]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (φ.le_opNorm _).trans ?_
    apply (mul_le_of_le_one_left (norm_nonneg _) hp).trans
    exact (B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) b)
  · refine ((φ.comp (leak H V k j (t-u))).le_opNorm (A z)).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) ((A.le_opNorm z).trans
      (by rw [hz,mul_one]; exact a))

/-- Use a time interval of length one in the overlap of the two
    unit windows. Nonnegative integrands allow the windows to be enlarged. -/
theorem overlap_bound {f g : ℝ → ℝ} {t b : ℝ} (ht : |t| ≤ 1)
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1)
    (pf : ∀ u, 0 ≤ f u) (pg : ∀ u, 0 ≤ g u) (bd : ∀ u, b ≤ f u + g (t-u)) :
    b ≤ (∫ u in (-1:ℝ)..1, f u) + ∫ u in (-1:ℝ)..1, g u := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  obtain ⟨a,l,r,l',r'⟩ : ∃ a : ℝ, -1 ≤ a ∧ a+1 ≤ 1 ∧ -1 ≤ t-(a+1) ∧ t-a ≤ 1 := by
    rcases le_total 0 t with h|h
    · exact ⟨0,by linarith,by linarith,by linarith,by linarith⟩
    · exact ⟨-1,by linarith,by linarith,by linarith,by linarith⟩
  have hf' : IntervalIntegrable f volume a (a+1) := hf.mono_set (by
    rw [Set.uIcc_of_le (by linarith : a ≤ a+1),Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc l r)
  have hg' : IntervalIntegrable (fun u => g (t-u)) volume a (a+1) := by
    have q : IntervalIntegrable g volume (t-(a+1)) (t-a) := hg.mono_set (by
      rw [Set.uIcc_of_le (by linarith : t-(a+1) ≤ t-a),Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc l' r')
    simpa only [sub_sub_cancel] using (q.comp_sub_left t).symm
  have q := intervalIntegral.integral_mono_on (a:=a) (b:=a+1) (by linarith)
    (intervalIntegrable_const (c:=b)) (hf'.add hg') (fun u _ => bd u)
  rw [intervalIntegral.integral_const,add_sub_cancel_left,one_smul,
    intervalIntegral.integral_add hf' hg',intervalIntegral.integral_comp_sub_left] at q
  exact q.trans (add_le_add
    (intervalIntegral.integral_mono_interval l (by linarith) r (Filter.Eventually.of_forall pf) hf)
    (intervalIntegral.integral_mono_interval l' (by linarith) r' (Filter.Eventually.of_forall pg) hg))

def smallIntegral (g : ℝ → ℝ) (b : ℝ) : Prop :=
  IntervalIntegrable g volume (-1) 1 ∧ (∫ u in (-1:ℝ)..1, g u) ≤ b

/-- Integrate first and take the supremum over fixed vectors only afterwards. -/
def AveragedStep (H : SpinMatrix n d) (V : ℕ → Slice n d) (s C : ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j →
    (∀ z : HS n d, ‖z‖ = 1 →
      smallIntegral (fun u => ‖leak H V i j u z‖) (C*(1/((j:ℝ)+1-i))^s)) ∧
    (∀ φ : HS n d →L[ℂ] ℂ, ‖φ‖ ≤ 1 →
      smallIntegral (fun u => ‖φ.comp (leak H V i j u)‖) (C*(1/((j:ℝ)+1-i))^s))

theorem step_of_average {s C : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ C) (hh : H.IsHermitian)
    {V : ℕ → Slice n d} (avg : AveragedStep H V s C) :
    UnitStep H V s (2*C*(2:ℝ)^s) := by
  intro i j t hij ht
  let k := (i+j)/2
  have a : i ≤ k := by unfold k; omega
  have b : k ≤ j := by unfold k; omega
  have c : (j:ℝ)+1-i ≤ 2*((k:ℝ)+1-i) := by
    have h : (i:ℝ)+j ≤ 2*(k:ℝ)+1 := by
      exact_mod_cast (show i+j ≤ 2*k+1 by unfold k; omega)
    linarith
  have e : (j:ℝ)+1-i ≤ 2*((j:ℝ)+1-k) := by
    have h : 2*(k:ℝ) ≤ (i:ℝ)+j := by
      exact_mod_cast (show 2*k ≤ i+j by unfold k; omega)
    linarith
  let D := (j:ℝ)+1-i
  have dp : 0 < D := by unfold D; linarith [show (i:ℝ) ≤ j by exact_mod_cast hij]
  have bound (d : ℝ) (h : D ≤ 2*d) :
      C*(1/d)^s ≤ C*((2:ℝ)^s*(1/D)^s) := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ 1/D)]
    have pos : 0 < d := by linarith
    apply mul_le_mul_of_nonneg_left _ hc
    apply Real.rpow_le_rpow (by positivity) _ hs
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ pos dp,one_mul]
    exact h
  change ‖leak H V i j t‖ ≤ 2*C*(2:ℝ)^s*(1/D)^s
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro z hz
  obtain ⟨φ,hp,he⟩ := exists_dual_vector'' ℂ (leak H V i j t z)
  obtain ⟨h₁,m₁⟩ := (avg i k a).1 z hz
  obtain ⟨h₂,m₂⟩ := (avg k j b).2 φ hp
  have q := (overlap_bound ht h₁ h₂ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (leak_split hh V i j k z hz φ hp t)).trans
      (add_le_add (m₁.trans (bound _ c)) (m₂.trans (bound _ e)))
  rw [he,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at q
  exact q.trans (le_of_eq (by ring))
def TimeInput (d : ℕ) {α β J : ℝ} (ha : 2 < α) (hb : 0 < β) (hj : 0 ≤ J) : Prop :=
  ∃ s C : ℝ, 1 < s ∧ 0 ≤ C ∧
  ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
  ∃ P : Bonds α J H, ∀ x y : Fin n, x ≠ y →
    AveragedStep H (segments (chartFamily ha hb hj P x y)) s C

theorem upper_of_average (d : ℕ) (α β J ε : ℝ) (ha : 2 < α) (hb : 0 < β)
    (hj : 0 ≤ J) (he : 0 < ε) (step : TimeInput d ha hb hj) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (H : SpinMatrix n d), IsPowerLawHamiltonian α J H →
        ∀ (x y : Fin n), x ≠ y → ∀ (A B : SpinMatrix n d),
          IsUnitObservable x A → IsUnitObservable y B →
          ∀ t : ℝ, |t| ≤ c * siteDistance x y →
            thermalFrobenius β H (heisenberg H A t * B - B * heisenberg H A t) ≤ ε := by
  apply upper_of_step d α β J ε ha hb hj he
  obtain ⟨s,C,hs,hc,get⟩ := step
  refine ⟨s,2*C*(2:ℝ)^s,hs,by positivity,?_⟩
  intro n H hh
  obtain ⟨P,test⟩ := get n H hh
  exact ⟨P,fun x y hxy => step_of_average (by linarith) hc hh.1 (test x y hxy)⟩

end SpinCut
end
