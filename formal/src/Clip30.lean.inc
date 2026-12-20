open scoped BigOperators
noncomputable section
namespace Clip30

-- The exact ordering in the combined perturbation, without a commutativity hypothesis.
theorem joint_order {R : Type*} [Ring R] (V F H : R) :
    V*F+(F*H-H*F) = F*V+(F*(H-V)-(H-V)*F) := by
  noncomm_ring

theorem boundary_pullback {R : Type*} [Ring R] (W Q A : R) :
    W*(Q*A)-Q*(W*A) = (W*Q-Q*W)*A := by
  noncomm_ring

theorem crossing_split {R : Type*} [Ring R] (W T Q A : R) (h : T*Q = Q*T) :
    W*(Q*A)-Q*(W*A) = (W-T)*(Q*A)-Q*((W-T)*A) := by
  have ht : T*(Q*A) = Q*(T*A) := by rw [← mul_assoc,h,mul_assoc]
  rw [sub_mul, sub_mul, mul_sub, ht]
  abel

theorem phase_factor (v f g u : ℝ) :
    v*f+(g-f)*u = v*g+(g-f)*(u-v) := by ring

-- Diagonal clipping and shell estimates.
def clip (d t : ℝ) := max (-d) (min d t)

theorem clip_inside {d t : ℝ} (h : |t| ≤ d) : clip d t = t := by
  rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem clip_size {d : ℝ} (hd : 0 ≤ d) (t : ℝ) : |clip d t| ≤ d := by
  rw [clip,abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_error {d : ℝ} (hd : 0 ≤ d) (t : ℝ) : |t-clip d t| ≤ |t| := by
  unfold clip
  rcases le_total t (-d) with h|h
  · rw [min_eq_right (by linarith : t ≤ d),max_eq_left h,
      abs_of_nonpos (by linarith : t - -d ≤ 0),abs_of_nonpos (by linarith : t ≤ 0)]
    linarith
  · rcases le_total t d with k|k
    · rw [min_eq_right k,max_eq_right h,sub_self,abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left k,max_eq_right (by linarith : -d ≤ d),
        abs_of_nonneg (sub_nonneg.mpr k),abs_of_nonneg (by linarith : 0 ≤ t)]
      linarith

theorem good_rectangle {a b m k : ℝ} (hk : 0 ≤ k)
    (ha : a^2 ≤ m) (hb : b^2 ≤ m) : |k*a*b| ≤ k*m := by
  rw [abs_le]
  constructor
  · have h : -m ≤ a*b := by nlinarith [sq_nonneg (a+b)]
    nlinarith [mul_le_mul_of_nonneg_left h hk]
  · have h : a*b ≤ m := by nlinarith [sq_nonneg (a-b)]
    nlinarith [mul_le_mul_of_nonneg_left h hk]

theorem two_shells {d m : ℝ} (hd : 0 < d) (hm : 0 ≤ m) :
    min d (m/d) ≤ Real.sqrt m := by
  rcases le_total d (Real.sqrt m) with h|h
  · exact le_trans (min_le_left _ _) h
  · refine le_trans (min_le_right _ _) ((div_le_iff₀ hd).mpr ?_)
    nlinarith [Real.sq_sqrt hm, mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg m)]

theorem rare_transfer {A z r : ℝ} (ha : 0 ≤ A) (hz : z ≤ r)
    (h : A*r ≤ 1) : A*z ≤ 1 := (mul_le_mul_of_nonneg_left hz ha).trans h

-- The far term in a narrow window. x is the square root of its scale.
theorem outer_slice {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*min (x^2) (y^2) ≤ y*x^2 := by
  rcases le_total x y with h|h
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hx)
      (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  · refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hx) ?_
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hx hy)]

theorem integrated_outer {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (y D : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hx : ∀ i ∈ s, 0 ≤ x i) (hy : 0 ≤ y)
    (hd : ∑ i ∈ s, p i*(x i)^2 ≤ D) :
    ∑ i ∈ s, p i*(x i*min ((x i)^2) (y^2)) ≤ y*D := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hy)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    _ ≤ p i*(y*(x i)^2) := mul_le_mul_of_nonneg_left (outer_slice (hx i hi) hy) (hp i hi)
    _ = y*(p i*(x i)^2) := by ring

theorem joint_cost {a b c n P k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hn : 0 ≤ n) (hk : 0 ≤ k) (hp : 0 ≤ P) :
    (a*(k+n^2)+b*n+c*n^2)*min (n^2) (P^2) ≤
      (a*(k+P^2)+b*P+c*P^2)*n^2 := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (n^2) (P^2)) (mul_nonneg ha hk)
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (n^2) (P^2))
    (mul_nonneg (add_nonneg ha hc) (sq_nonneg n))
  have h3 := mul_le_mul_of_nonneg_left (outer_slice hn hp) hb
  linarith only [h1,h2,h3]

-- Power arithmetic for the iteration.
def step (a : ℝ) := (1+2*a)/(3+4*a)
def root : ℝ := (Real.sqrt 17-1)/8

theorem root_bounds : 39/100 < root ∧ root < 2/5 := by
  unfold root
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have h0 := Real.sqrt_nonneg (17:ℝ)
  constructor <;> nlinarith

theorem root_poly : 4*root^2 + root - 1 = 0 := by
  unfold root
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]

theorem fixed_point : step root = root := by
  have hr := root_bounds.1
  unfold step
  apply (div_eq_iff (by linarith : 3+4*root ≠ 0)).mpr
  linarith [root_poly]

theorem step_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    step a - step b = 2*(a-b)/((3+4*a)*(3+4*b)) := by
  unfold step
  field_simp
  ring

theorem contraction {a : ℝ} (ha : root ≤ a) :
    0 ≤ step a-root ∧ step a-root ≤ (a-root)/10 := by
  have hr := root_bounds.1
  have hs : 20 ≤ (3+4*a)*(3+4*root) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ 3+4*root)]
  have h := step_gap (a:=a) (b:=root) (by linarith) (by linarith)
  rw [fixed_point] at h
  rw [h]
  refine ⟨div_nonneg (by linarith) (by linarith), (div_le_iff₀ (by linarith)).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha)]

theorem midpoint {a : ℝ} (ha : root ≤ a) :
    (a+step a)/2-root ≤ (11/20)*(a-root) := by linarith [(contraction ha).2]

theorem speed_margin {a v e : ℝ} (ha : a ≤ 51/100) (he : 0 < e)
    (h : 10*e < (3+4*a)*v-(1+2*a)) :
    a*(2-4*v+3*e)+(2*v-e)-v < 4*v-1-3*e := by
  nlinarith [mul_le_mul_of_nonneg_right ha he.le]

theorem defect_margin {v e : ℝ} (he : 0 < e) :
    1+(4*v-1-3*e)-2*(2*v-e) < 0 := by linarith

theorem far_margin {v e : ℝ} (he : 0 < e) (hv : v < 1/2) :
    (4*v-1-3*e)/2 < v := by linarith

theorem box_margin {v e : ℝ} (he : 0 < e) : 1+(2*v-e)/2 < 1+v := by linarith

theorem sample_power : 3*(391/1000:ℝ)/(1+3*(391/1000)) < 54/100 := by norm_num

end Clip30
end
