open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
open Filter Topology
open scoped Real

def carrier (x t : ℝ) := Complex.exp (Complex.I*x*t)

theorem carrier_norm (x t : ℝ) : ‖carrier x t‖ = 1 := by
  simp [carrier,Complex.norm_exp]

def packet (r x : ℝ) (k : ℕ) (t : ℝ) : ℂ := -(mode r k t : ℂ) * carrier x t

theorem packet_int {r : ℝ} (hr : 0 < r) (x : ℝ) (k : ℕ) :
    Integrable (packet r x k) ∧
    (∫ t, packet r x k t) =
      -((r:ℂ)/(π * freq r k)) *
      (1 / ((freq r k:ℂ) + Complex.I*x) - 1 / (-(freq r k:ℂ) + Complex.I*x)) := by
  have h := bell_transform (freq_pos hr k) x
  have e : packet r x k = fun t =>
      -((r:ℂ)/(π * freq r k)) * ((bell (freq r k) t:ℂ) * carrier x t) := by
    funext t
    unfold packet mode
    push_cast
    ring
  rw [e,integral_const_mul]
  exact ⟨h.1.const_mul _,congrArg (_ * ·) h.2⟩

theorem response_sum {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasSum (fun k => ∫ t, packet r x k t) (response (bath r) x) := by
  have h : Summable fun k => ∫ t, ‖packet r x k t‖ := by
    simp only [packet,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mode_pos hr _ _),carrier_norm,mul_one]
    exact mass_sum hr
  have q := hasSum_integral_of_summable_integral_norm (fun k => (packet_int hr x k).1) h
  have e (t : ℝ) : (∑' k, packet r x k t) = bath r t * carrier x t := by
    simp only [packet,tsum_mul_right,tsum_neg,bath,Complex.ofReal_tsum]
  simp_rw [e] at q
  exact q

theorem pair_algebra {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    1 / ((-((a:ℂ)+Complex.I*x))/r) + 1 / ((-(-(a:ℂ)+Complex.I*x))/r) =
      (-(π:ℂ)*Complex.I*x) * (-((r:ℂ)/(π*a)) *
        (1 / ((a:ℂ)+Complex.I*x) - 1 / (-(a:ℂ)+Complex.I*x))) := by
  have hn : (a:ℂ)+Complex.I*x ≠ 0 := fun e =>
    ha.ne' (by simpa using congrArg Complex.re e)
  have hm : -(a:ℂ)+Complex.I*x ≠ 0 := fun e =>
    ha.ne' (by simpa using congrArg Complex.re e)
  field_simp
  ring

theorem pair_packet {r : ℝ} (hr : 0 < r) (x : ℝ) (k : ℕ) :
    1 / (halfPole r x - ((k:ℂ)+1)) + 1 / (halfPole r x + k) =
      (-(π:ℂ)*Complex.I*x) * ∫ t, packet r x k t := by
  have h₁ : halfPole r x - ((k:ℂ)+1) = (-((freq r k:ℂ)+Complex.I*x))/r := by
    unfold halfPole freq
    push_cast
    field_simp
    ring
  have h₂ : halfPole r x + k = (-(-(freq r k:ℂ)+Complex.I*x))/r := by
    unfold halfPole freq
    push_cast
    field_simp
    ring
  rw [h₁,h₂,(packet_int hr x k).2,pair_algebra (freq_pos hr k) hr]

theorem response_cot {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (π:ℂ) * Complex.cot (π*halfPole r x) =
      (-(π:ℂ)*Complex.I*x) * response (bath r) x := by
  have h := cot_shift (pole_off r x)
  simp_rw [pair_packet hr x] at h
  exact tendsto_nhds_unique h ((response_sum hr x).mul_left _).tendsto_sum_nat

end SpinCut
end
