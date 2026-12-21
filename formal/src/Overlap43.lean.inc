noncomputable section
namespace Overlap43

theorem reflection (u v r : ℝ) :
    (u-r*v)^2+(r*u-v)^2 =
      ((1+r)^2*(u-v)^2+(1-r)^2*(u+v)^2)/2 := by ring

theorem diff_floor (u v r : ℝ) :
    (1+r)^2*(u-v)^2 ≤ 2*((u-r*v)^2+(r*u-v)^2) := by
  rw [reflection]
  nlinarith [mul_nonneg (sq_nonneg (1-r)) (sq_nonneg (u+v))]

theorem equal_sign (u r : ℝ) : (u-r*u)^2+(r*u-u)^2 = 2*(1-r)^2*u^2 := by ring

theorem splitting (u v c : ℝ) :
    ((1+c)*(u-v)^2+(1-c)*(u+v)^2)/4 = (u^2+v^2)/2 - c*u*v := by ring

theorem diff_control (u v c : ℝ) (hc : 0 ≤ c) (h : c ≤ 1) :
    (u-v)^2/4 ≤ (u^2+v^2)/2 - c*u*v := by
  rw [← splitting]
  nlinarith [mul_nonneg hc (sq_nonneg (u-v)),
             mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (u+v))]

theorem common_control (u v c : ℝ) (hc : 0 ≤ c) :
    (1-c)*(u^2+v^2)/2 ≤ (u^2+v^2)/2 - c*u*v := by
  nlinarith [mul_nonneg hc (sq_nonneg (u-v))]

theorem total_control (u v c : ℝ) (hc : 0 ≤ c) (h : c ≤ 1) :
    (u^2+v^2)/2 - c*u*v ≤ u^2+v^2 := by
  nlinarith [mul_nonneg hc (sq_nonneg (u+v)),
    mul_nonneg (sub_nonneg.mpr h) (add_nonneg (sq_nonneg u) (sq_nonneg v))]

theorem centered (x m q : ℝ) : q - m^2 = (q-2*x*m+x^2)-(x-m)^2 := by ring

theorem record_variance (x m q : ℝ) : q-m^2 ≤ q-2*x*m+x^2 := by
  nlinarith [sq_nonneg (x-m)]

theorem energy_moment (e f z : ℝ) :
    2*(e-f)*z^2 = e*z^2 - 2*z*f*z + z^2*e := by ring

theorem lipschitz_charge {ι : Type*} (s : Finset ι) (w g a : ι → ℝ)
    {u c b : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hc : 0 ≤ c) (ha : ∀ i ∈ s, u-c*g i ≤ a i)
    (hb : ∑ i ∈ s, w i*g i ≤ b) :
    (∑ i ∈ s, w i)*u-c*b ≤ ∑ i ∈ s, w i*a i := by
  calc
    _ ≤ (∑ i ∈ s, w i)*u-c*∑ i ∈ s, w i*g i :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hb hc) _
    _ = ∑ i ∈ s, w i*(u-c*g i) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (hw i hi)

theorem duplicate_bond (p q s t : ℝ) :
    (p+q)*(s+t)+(p-q)*(s-t) = 2*(p*s+q*t) := by ring

theorem duplicate_difference (p q s t : ℝ) :
    (p+q)*(s+t)-(p-q)*(s-t) = 2*(p*t+q*s) := by ring

theorem paired_commutator {A : Type*} [Ring A] (a b : A) :
    a*(a*b-b*a)-(a*b-b*a)*a = a^2*b+b*a^2-2*a*b*a := by noncomm_ring

theorem overlap_bound {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    {q b : ℝ} (hw : ∀ i ∈ s, w i ≤ q) (hz : ∀ i ∈ s, 0 ≤ z i)
    (hq : 0 ≤ q) (hb : ∑ i ∈ s, z i ≤ b) :
    ∑ i ∈ s, w i*z i ≤ q*b := by
  calc
    _ ≤ ∑ i ∈ s, q*z i := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hw i hi) (hz i hi)
    _ = q*∑ i ∈ s, z i := (Finset.mul_sum s z q).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hq

end Overlap43
end
