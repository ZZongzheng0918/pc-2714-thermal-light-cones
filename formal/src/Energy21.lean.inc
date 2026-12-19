open scoped BigOperators
noncomputable section
namespace EnergyTransport21

/- Control of the normalized weights of several ranges in a common energy bin. -/
theorem shifted_price {β w a b : ℝ} (hβ : 0 ≤ β) (h : b ≤ a+w) :
    Real.exp (β*b) ≤ Real.exp (β*w) * Real.exp (β*a) := by
  rw [← Real.exp_add, ← mul_add]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (by linarith) hβ

theorem bin_cost {ι : Type*} (s : Finset ι) (d p z : ι → ℝ)
    {r e : ℝ} (hr : 0 ≤ r)
    (hp : ∀ i ∈ s, p i ≤ r * d i)
    (hz : ∀ i ∈ s, 0 ≤ z i)
    (he : ∀ i ∈ s, d i * z i ≤ e * d i) :
    (∑ i ∈ s, p i * z i) ≤ r * e * ∑ i ∈ s, d i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  calc
    _ ≤ r * d i * z i := mul_le_mul_of_nonneg_right (hp i hi) (hz i hi)
    _ = r * (d i * z i) := mul_assoc _ _ _
    _ ≤ r * (e * d i) := mul_le_mul_of_nonneg_left (he i hi) hr
    _ = _ := (mul_assoc _ _ _).symm

theorem price_mass {ι : Type*} (s : Finset ι) (p a d : ι → ℝ)
    {r w : ℝ} (hr : 0 ≤ r)
    (hp : ∀ i ∈ s, p i ≤ r*d i)
    (hd : ∀ i ∈ s, 0 ≤ d i)
    (ha : ∀ i ∈ s, a i ≤ w)
    (hz : (∑ i ∈ s, d i) ≤ 1) :
    (∑ i ∈ s, p i * Real.exp (a i)) ≤ r * Real.exp w := by
  refine le_trans (bin_cost s d p (fun i => Real.exp (a i))
    (e := Real.exp w) hr hp (fun _ _ => (Real.exp_pos _).le) ?_) ?_
  · intro i hi
    rw [mul_comm (Real.exp w)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ha i hi)) (hd i hi)
  · exact mul_le_of_le_one_right (by positivity) hz

theorem word_count {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {w M : ℝ} (hw : 0 < w) (hf : ∀ i ∈ s, w ≤ f i)
    (hM : ∑ i ∈ s, f i ≤ M) :
    (s.card : ℝ) ≤ M/w := by
  apply (le_div_iff₀ hw).mpr
  have h := Finset.sum_le_sum hf
  exact le_trans (by simpa using h) hM

theorem coefficient_tail {ι : Type*} (s : Finset ι) (b a : ι → ℝ)
    {m : ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    (ha : ∀ i ∈ s, m ≤ a i) :
    (∑ i ∈ s, b i) ≤ Real.exp (-m) * ∑ i ∈ s, b i * Real.exp (a i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  calc
    b i = b i * Real.exp 0 := by simp
    _ ≤ b i * Real.exp (-m+a i) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [ha i hi])) (hb i hi)
    _ = _ := by rw [Real.exp_add]; ring

theorem offset_tail {k l θ A x : ℝ} 
    (hu : x ≤ A * Real.exp (θ*(1-k+l)))
    (hd : x ≤ A * Real.exp (θ*(1-l+k))) :
    x ≤ A * Real.exp (θ*(1-|k-l|)) := by
  rcases le_total k l with h|h
  · rw [abs_of_nonpos (by linarith : k-l ≤ 0)]
    rw [show 1 - -(k-l) = 1-l+k by ring]
    exact hd
  · rw [abs_of_nonneg (by linarith : 0 ≤ k-l)]
    rw [show 1-(k-l) = 1-k+l by ring]
    exact hu

theorem joint_split {x a b : ℝ} (hx : 0 ≤ x) (h : x ≤ a+b) :
    x^2 ≤ 2*a^2+2*b^2 := by
  nlinarith [sq_nonneg (a-b), mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+b+x by linarith)]

theorem rare_weight {s c w r : ℝ}
    (hw : w ≤ c*s/2) (hr : r ≤ Real.exp (w-c*s)) :
    r ≤ Real.exp (-(c*s)/2) := by
  exact hr.trans (Real.exp_le_exp.mpr (by linarith))

theorem positive_complement {p u q e : ℝ} (hp : p = u+q) (hu : u ≤ e) :
    p-e ≤ q := by linarith

theorem block_near {a b x m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : x^2 ≤ a*b) (hm : a ≤ m) (hn : b ≤ m) :
    |x| ≤ m := by
  have hh : x^2 ≤ m^2 := by
    rw [pow_two m]
    exact hs.trans (mul_le_mul hm hn hb (ha.trans hm))
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem trace_shift {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    {z : ℝ} (hf : ∀ i ∈ s, |f i| ≤ z*g i) :
    |∑ i ∈ s, f i| ≤ z * ∑ i ∈ s, g i := by
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hf)

theorem pair_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 = ∑ i ∈ s, ∑ j ∈ s, f i * f j := by
  rw [pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

theorem signed_variance {s x y : ℝ} (h : s=x+y) :
    s^2=x^2+y^2+2*x*y := by rw [h]; ring

theorem layer_estimate {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (t : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) :
    ∑ i ∈ s, p i*x i ≤ t*(∑ i ∈ s, p i)+∑ i ∈ s, p i*max (x i-t) 0 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro i hi
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left (x i-t) 0) (hp i hi)]

theorem window_loss {x e d : ℝ} (hx : e ≤ x) (hu : x ≤ e+d) :
    |x-e| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩

theorem entropy_work {S D I β w a b p : ℝ} (hp : a ≤ S+β*w-D-I+p)
    (hb : p ≤ b) : a-b+D+I ≤ S+β*w := by linarith

theorem coherence_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (f : ι → ι → ℝ) (h : ∀ i ∈ s, ∀ j ∈ s, f i j ≤ (p i+p j)/2) :
    (∑ i ∈ s, ∑ j ∈ s, f i j) ≤ (s.card : ℝ)*(∑ i ∈ s, p i) := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (p i+p j)/2 :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (h i hi))
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring

end EnergyTransport21
end
