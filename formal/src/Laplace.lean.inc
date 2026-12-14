open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
open Filter Topology
open scoped Real

def bell (a t : ℝ) := Real.exp (-a * |t|)

theorem bell_transform {a : ℝ} (ha : 0 < a) (x : ℝ) :
    let F := fun t : ℝ => (bell a t : ℂ) * Complex.exp (Complex.I * x * t)
    Integrable F ∧ (∫ t, F t) = 1 / ((a:ℂ) + Complex.I*x) -
      1 / (-(a:ℂ) + Complex.I*x) := by
  intro F
  have h₁ : 0 < ((a:ℂ)+Complex.I*x).re := by simpa using ha
  have h₂ : (-(a:ℂ)+Complex.I*x).re < 0 := by simpa using ha
  have e₁ : Set.EqOn (fun t : ℝ => Complex.exp (((a:ℂ)+Complex.I*x)*t)) F (Set.Iic 0) := by
    intro t ht
    dsimp only [F,bell]
    rw [abs_of_nonpos ht,Complex.ofReal_exp,← Complex.exp_add]
    push_cast
    congr 1
    ring
  have e₂ : Set.EqOn (fun t : ℝ => Complex.exp ((-(a:ℂ)+Complex.I*x)*t)) F (Set.Ioi 0) := by
    intro t ht
    dsimp only [F,bell]
    rw [abs_of_pos ht,Complex.ofReal_exp,← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hi : Integrable F := by
    rw [← integrableOn_univ,← Set.Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
    exact ⟨(integrableOn_exp_mul_complex_Iic h₁ 0).congr_fun e₁ measurableSet_Iic,
      (integrableOn_exp_mul_complex_Ioi h₂ 0).congr_fun e₂ measurableSet_Ioi⟩
  refine ⟨hi,?_⟩
  rw [← integral_add_compl (s:=Set.Iic 0) measurableSet_Iic hi,Set.compl_Iic,
    ← setIntegral_congr_fun measurableSet_Iic e₁,← setIntegral_congr_fun measurableSet_Ioi e₂,
    integral_exp_mul_complex_Iic h₁,integral_exp_mul_complex_Ioi h₂]
  simp [sub_eq_add_neg,neg_div]

theorem bell_mass {a : ℝ} (ha : 0 < a) :
    Integrable (bell a) ∧ (∫ t, bell a t) = 2/a := by
  have hi := bell_transform ha 0
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,
    add_zero,integral_complex_ofReal,div_neg,sub_neg_eq_add] at hi
  refine ⟨?_,?_⟩
  · have q : Integrable (fun t => ((bell a t : ℂ)).re) := hi.1.re
    simpa only [Complex.ofReal_re] using q
  · apply Complex.ofReal_injective
    rw [hi.2]
    push_cast
    ring

def freq (r : ℝ) (k : ℕ) := r * ((k:ℝ)+1/2)
def mode (r : ℝ) (k : ℕ) (t : ℝ) := r/(π * freq r k) * bell (freq r k) t
def bath (r t : ℝ) : ℂ := -↑(∑' k, mode r k t)

variable {r : ℝ}
theorem freq_pos (hr : 0 < r) (k : ℕ) : 0 < freq r k := by unfold freq; positivity

theorem mode_int (hr : 0 < r) (k : ℕ) : Integrable (mode r k) :=
  (bell_mass (freq_pos hr k)).1.const_mul _

theorem mode_pos (hr : 0 < r) (k : ℕ) (t : ℝ) : 0 < mode r k t := by
  have hp := freq_pos hr k
  unfold mode bell
  positivity

theorem mode_mass (hr : 0 < r) (k : ℕ) :
    (∫ t, mode r k t) = (2/(π*r)) * (1/((k:ℝ)+1/2)^2) := by
  unfold mode
  rw [integral_const_mul,(bell_mass (freq_pos hr k)).2]
  unfold freq
  field_simp

theorem mass_sum (hr : 0 < r) : Summable (fun k => ∫ t, mode r k t) := by
  simp_rw [mode_mass hr]
  apply Summable.mul_left
  have h := (Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_
    (((summable_nat_add_iff 1).mpr h).mul_left 4)
  intro k
  push_cast
  field_simp
  nlinarith [(Nat.cast_nonneg (α:=ℝ) k)]

theorem bath_int (hr : 0 < r) : Integrable (bath r) := by
  have h := mass_sum hr
  have hn : Summable fun k => ∫ t, ‖mode r k t‖ := by
    simpa only [Real.norm_eq_abs,abs_of_pos (mode_pos hr _ _)] using h
  have hs := integral_tsum_of_summable_integral_norm (mode_int hr) hn
  have hp : 0 < ∫ t, ∑' k, mode r k t := by
    rw [← hs]
    exact h.tsum_pos (fun k => integral_nonneg (fun t => (mode_pos hr k t).le)) 0
      (by rw [mode_mass hr]; positivity)
  have hi : Integrable (fun t => ∑' k, mode r k t) := by
    by_contra e
    exact hp.ne' (integral_undef e)
  exact hi.ofReal.neg

end SpinCut
end
