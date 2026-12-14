open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

open scoped Real

/-- No limiting value at the logarithmic singularity is needed. -/
theorem bath_mass {β : ℝ} (hb : 0 < β) :
    (∫ t, ‖bath (pitch β) t‖) = β/4 := by
  have h := (bath_filter hb).law 0
  simp only [response,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,
    intervalIntegral.integral_const,sub_zero,one_smul] at h
  have e (t : ℝ) : (‖bath (pitch β) t‖ : ℂ) = -bath (pitch β) t := by
    have hn : 0 ≤ ∑' k, mode (pitch β) k t :=
      tsum_nonneg (fun k => (mode_pos (pitch_pos hb) k t).le)
    simp only [bath,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,neg_neg]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [e,integral_neg]
  push_cast
  linear_combination -h/2

theorem common_flow {β : ℝ} (hb : 0 < β) :
    ∃ f : ℝ → ℂ, Integrable f ∧ (∫ t, ‖f t‖) = β/4 ∧
    ∀ {n d : ℕ} {H : SpinMatrix n d} {α J : ℝ} (hj : 0 ≤ J)
      (P : Bonds α J H) (R : Finset (Fin n)), Nonempty (AffineFlow hj f β P R) :=
  ⟨bath (pitch β),(bath_filter hb).int,bath_mass hb,fun hj P R => affine_exists hj P R (bath_filter hb)⟩

variable {α β J : ℝ}

theorem flow_budget (ha : 2 < α) (hb : 0 < β) (hj : 0 ≤ J)
    (P : Bonds α J H) (R : Finset (Fin n)) (st : ∃ b, Straight R b)
    (V : AffineFlow hj (bath (pitch β)) β P R)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    let B := Real.exp (β/4 * (J*edgeSeries α) + 1)
    ‖V.S u‖ ≤ B ∧ ‖V.T u‖ ≤ B := by
  simpa only [growth,generatorBound,bath_mass hb] using
    flow_growth ha (bath_filter hb).int st V u hu


def heatFlow (hb : 0 < β) (hj : 0 ≤ J) (P : Bonds α J H)
    (x y : Fin n) (k : ℕ) :=
  Classical.choice (affine_exists hj P (rightOf x y k) (bath_filter hb))

def chartFamily (ha : 2 < α) (hb : 0 < β) (hj : 0 ≤ J)
    (P : Bonds α J H) (x y : Fin n) :
    TransportFamily hj (bath (pitch β)) β (allowance α J (bath (pitch β))) P x y :=
  { chart := fun k => Classical.choose
      (bounded_chart ha (bath_filter hb).int (right_straight x y k) (heatFlow hb hj P x y k))
    path := fun k => (Classical.choose_spec
      (bounded_chart ha (bath_filter hb).int (right_straight x y k)
        (heatFlow hb hj P x y k))).2.2 }

theorem exact_segment (ha : 2 < α) (hb : 0 < β) (hj : 0 ≤ J)
    (P : Bonds α J H) (x y : Fin n) (k : ℕ) (z : HS n d) :
    z ∈ segments (chartFamily ha hb hj P x y) k ↔
      ∃ Y : SpinMatrix n d, Away (rightOf x y k) Y ∧
      z = vec ((heatFlow hb hj P x y k).S 1 * Y * (heatFlow hb hj P x y k).T 1 * omega β H) := by
  let G := chartFamily ha hb hj P x y
  have e := Classical.choose_spec (bounded_chart ha (bath_filter hb).int
    (right_straight x y k) (heatFlow hb hj P x y k))
  have es : (G.chart k).S = (heatFlow hb hj P x y k).S 1 := e.1
  have et : (G.chart k).T = (heatFlow hb hj P x y k).T 1 := e.2.1
  change (∃ Y : SpinMatrix n d, Away (rightOf x y k) Y ∧
      z = vec ((G.chart k).S * Y * (G.chart k).T * omega β H)) ↔ _
  rw [es,et]

end SpinCut
end
