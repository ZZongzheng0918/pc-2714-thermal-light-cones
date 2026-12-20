open scoped BigOperators
noncomputable section
namespace SignedWork26

-- Signed difference of two continuity equations, with a boundary remainder.
theorem integrated_sign {ι : Type*} (s : Finset ι) (full cut : ι → ℝ)
    (w a b e : ℝ) (h₁ : a = ∑ i ∈ s, full i)
    (h₂ : b = ∑ i ∈ s, cut i) (h : |w - (a-b)| ≤ e) :
    w ≤ (∑ i ∈ s, (full i - cut i)) + e := by
  rw [Finset.sum_sub_distrib, ← h₁, ← h₂]
  linarith [(abs_le.mp h).2]

-- Layer cake on integer energies. The reference zero cancels.
theorem layer_difference {ι κ : Type*} (s : Finset ι) (T : Finset κ)
    (p q E : ι → ℝ) (hit : ι → κ → ℝ)
    (h : ∀ i ∈ s, E i = ∑ k ∈ T, hit i k) :
    (∑ i ∈ s, E i * (p i - q i)) =
      ∑ k ∈ T, ((∑ i ∈ s, hit i k * p i) - ∑ i ∈ s, hit i k * q i) := by
  calc
    _ = ∑ i ∈ s, ∑ k ∈ T, hit i k * (p i - q i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [← Finset.sum_mul, h i hi]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _

-- A uniform bound on the multiplicity of translated energy strips.
theorem sum_windows {ι κ : Type*} (s : Finset ι) (T : Finset κ)
    (p : ι → ℝ) (a : ι → κ → ℝ) (m : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s, p i = 1)
    (h : ∀ i ∈ s, ∑ k ∈ T, a i k ≤ m) :
    ∑ k ∈ T, ∑ i ∈ s, p i * a i k ≤ m := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i ∈ s, p i * m := by
      refine Finset.sum_le_sum ?_
      intro i hi
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h i hi) (hp i hi)
    _ = m := by rw [← Finset.sum_mul, ht, one_mul]

theorem weighted_pairs {ι κ : Type*} (s : Finset ι) (T : Finset κ)
    (u v : ι → κ → ℝ) (c : ι → ℝ) (M : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hu : ∀ i ∈ s, ∑ k ∈ T, (u i k)^2 ≤ M)
    (hv : ∀ i ∈ s, ∑ k ∈ T, (v i k)^2 ≤ M) :
    (∑ i ∈ s, ∑ k ∈ T, c i * (u i k * v i k)) ≤ (∑ i ∈ s, c i)*M := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hc i hi)
  have e : ∑ k ∈ T, 2 * (u i k * v i k) ≤
      ∑ k ∈ T, ((u i k)^2 + (v i k)^2) :=
    Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (u i k - v i k)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at e
  linarith [hu i hi, hv i hi]

theorem coherent_and_diagonal {z w d M : ℝ}
    (hd : 0 ≤ d) (hu : d ≤ 1) (hm : 0 ≤ M)
    (h₁ : z ≤ d^2*M) (h₂ : w ≤ d*M) : z + 2*w ≤ 3*d*M := by
  nlinarith [mul_le_mul_of_nonneg_right (show d^2 ≤ d by nlinarith) hm]

theorem transfer_work {inE outE shift δ strip tail : ℝ}
    (h : outE - shift - inE ≤ 3*δ*strip + tail) :
    outE - inE ≤ shift + 3*δ*strip + tail := by linarith

theorem gain_at_pair {D₀ D₁ D₂ t j c : ℝ}
    (h₁ : D₀-D₁ ≤ 3*t*j+c) (h₂ : 7*t*j ≤ D₂-D₁) :
    4*t*j-c ≤ D₂-D₀ := by
  linarith

theorem obstruction {G S W b c : ℝ} (hb : 0 < b)
    (hg : G ≤ S + b*W + c) (hs : S ≤ G/4) (hc : c ≤ G/4) :
    G/(2*b) ≤ W := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem above_threshold {W d ε r a : ℝ}
    (h : W ≤ d + r*ε + a) (hr : 0 < r) :
    (W-d-a)/r ≤ ε := by
  rw [div_le_iff₀ hr]
  nlinarith

theorem conditional_absorb {M e S m : ℝ} (hm : 0 < m)
    (h : m*M ≤ S + e) (he : e ≤ m*M/2 + 1) :
    M ≤ (2*S+2)/m := by
  rw [le_div_iff₀ hm]
  nlinarith

theorem finite_time_rms {ι : Type*} (T : Finset ι) (p x : ι → ℝ)
    (t V : ℝ) (ht : ∑ i ∈ T, p i = t)
    (hp : ∀ i ∈ T, 0 ≤ p i) (hv : ∀ i ∈ T, (x i)^2 ≤ V) :
    (∑ i ∈ T, p i*x i)^2 ≤ t^2*V := by
  have hb : (∑ i ∈ T, p i*(x i)^2) ≤ t*V := by
    rw [← ht, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hv i hi) (hp i hi)
  have hn : 0 ≤ t := by rw [← ht]; exact Finset.sum_nonneg hp
  by_cases hz : t = 0
  · have zero : ∀ i ∈ T, p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hp).mp (ht.trans hz)
    rw [Finset.sum_eq_zero (fun i hi => by rw [zero i hi, zero_mul]), hz]
    simp
  let z := ∑ i ∈ T, p i*x i
  have h₀ : 0 ≤ ∑ i ∈ T, (p i*(x i)^2*t^2 - p i*x i*(2*z*t) + p i*z^2) := by
    apply Finset.sum_nonneg
    intro i hi
    have eq : p i*(x i)^2*t^2 - p i*x i*(2*z*t) + p i*z^2 =
        p i * (x i*t-z)^2 := by ring
    rw [eq]
    exact mul_nonneg (hp i hi) (sq_nonneg _)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, ht] at h₀
  change 0 ≤ _ - z * _ + _ at h₀
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hn (Ne.symm hz))
  change t * z^2 ≤ t * (t^2*V)
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg t)]

-- A single contraction for the measured output. The two equalities are
-- Pythagoras on the orthogonal input energy sectors, before the map.
theorem central_loss {E : Type*} [NormedAddCommGroup E]
    (f : E →+ E) (hc : ∀ x, ‖f x‖ ≤ ‖x‖) (h u z : E) (δ : ℝ)
    (hh : ‖h + u‖^2 = ‖h‖^2 + ‖u‖^2)
    (hz : ‖h + u + z‖^2 = ‖h + u‖^2 + ‖z‖^2)
    (hd : 0 ≤ δ) (hs : ‖f z‖ ≤ δ * ‖z‖) :
    ‖f (h + u + z)‖^2 - ‖h‖^2 ≤ ‖u‖^2 + 2 * δ * ‖h + u + z‖^2 := by
  let x := h + u + z
  let y := h + u
  have hx : ‖x‖^2 = ‖y‖^2 + ‖z‖^2 := hz
  have h₁ : ‖y‖ ≤ ‖x‖ := by nlinarith [norm_nonneg x, sq_nonneg ‖z‖]
  have h₂ : ‖z‖ ≤ ‖x‖ := by nlinarith [norm_nonneg x, sq_nonneg ‖y‖]
  have h₃ : ‖f x‖ - ‖f y‖ ≤ δ * ‖x‖ := by
    have h₀ : ‖f x‖ ≤ ‖f y‖ + ‖f z‖ := by
      change ‖f (y + z)‖ ≤ _
      rw [map_add]
      exact norm_add_le _ _
    linarith [mul_le_mul_of_nonneg_left h₂ hd]
  have h₄ : ‖f x‖ + ‖f y‖ ≤ 2 * ‖x‖ := by linarith [hc x, hc y]
  have h₅ := mul_le_mul h₃ h₄ (by positivity) (by positivity)
  have h₆ : ‖f y‖^2 ≤ ‖y‖^2 := by nlinarith [hc y, norm_nonneg (f y)]
  change ‖y‖^2 = _ at hh
  change ‖f x‖^2 - ‖h‖^2 ≤ ‖u‖^2 + 2 * δ * ‖x‖^2
  nlinarith

theorem sector_price {ι : Type*} (s : Finset ι) (p L : ι → ℝ) (m : ℝ)
    (hp : ∀ j ∈ s, 0 ≤ p j) (hL : ∀ j ∈ s, L j ≤ m) :
    (∑ j ∈ s, p j * L j) ≤ m * ∑ j ∈ s, p j := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hL j hj) (hp j hj)

theorem linear_occupation {W b J r c p : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hW : J*r ≤ W) (h : W ≤ b + c*r*p) (hb : 2*b ≤ J*r) :
    J/(2*c) ≤ p := by
  apply (div_le_iff₀ (by positivity : 0 < 2*c)).mpr
  apply le_of_mul_le_mul_left _ hr
  nlinarith

end SignedWork26
end
