noncomputable section
namespace Packet39

-- Real and imaginary parts of cancellation of opposite damping.
theorem cross_real (d u v p q : ℝ) : (p+d*u) + (q-d*u) = p+q ∧
    (p+d*v) + (q-d*v) = p+q := by constructor <;> ring

theorem cut_commutator {A : Type*} [Ring A] (d h q : A) (comm : d*q=q*d) :
    (d-h)*q-q*(d-h)=q*h-h*q := by
  rw [sub_mul, mul_sub, comm]
  abel

theorem paired_resolvents {A : Type*} [Ring A] (r a q : A)
    (left : r*a=1) (right : a*r=1) :
    r*(a*q-q*a)*r=q*r-r*q := by
  rw [mul_sub, sub_mul, ← mul_assoc r a q, left, one_mul, ← mul_assoc r q a,
      mul_assoc (r*q) a r, right, mul_one]

theorem diagonal_left {j p a e : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (h : 2*a*p-j ≤ 2*e) : -2*e ≤ j :=
  by nlinarith [mul_nonneg ha hp]

theorem diagonal_right {j p a e : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (h : j+2*e ≥ 2*a*p) : -2*e ≤ j :=
  by nlinarith [mul_nonneg ha hp]

theorem diagonal_complement (p q a : ℝ) :
    2*a*(p+q)-2*a*q=2*a*p := by ring

theorem mixed_lower {a j e b c : ℝ} (ha : a ≤ b)
    (he : |c| ≤ e) (hj : j=b+c) : a-e ≤ j := by
  linarith [(abs_le.mp he).1]

theorem combine {u v j e h : ℝ} (hu : -2*e ≤ u) (hv : -2*e ≤ v)
    (hj : h-2*e ≤ j) (he : 8*e ≤ h) :
    h ≤ u+v+2*j := by linarith

theorem square_sum (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) :=
  by nlinarith [sq_nonneg (x-y)]

theorem budget {x y d : ℝ} (h : x^2+y^2 ≤ d) :
    (x+y)^2 ≤ 2*d := by linarith [square_sum x y]

theorem normalized {j h d m : ℝ} (hh : 0 ≤ h) (hm : 0 < m)
    (hd : m ≤ 2*d) (hj : h*d ≤ j) : h/2 ≤ j/m := by
  rw [le_div_iff₀ hm]
  nlinarith [mul_le_mul_of_nonneg_left hd hh]

theorem spectral_size {j h d a m : ℝ} (ha : 0 < a)
    (hj : h*d ≤ j) (hm : j ≤ 2*a*m) : h*d/(2*a) ≤ m := by
  rw [div_le_iff₀ (by positivity : 0 < 2*a)]
  nlinarith

theorem selection {n : ℕ} (p q : ℕ → ℝ) (b : ℝ)
    (h : b * ∑ i ∈ Finset.range n, q i < ∑ i ∈ Finset.range n, p i) :
    ∃ i ∈ Finset.range n, b * q i < p i := by
  by_contra! bad
  rw [Finset.mul_sum] at h
  exact (not_le.mpr h) (Finset.sum_le_sum bad)

theorem select_ratio {f g p b : ℝ} (hg : 0 < g)
    (hf : b*g ≤ f) (hp : f ≤ p) : b ≤ p/g := by
  rw [le_div_iff₀ hg]
  exact hf.trans hp

theorem opposite_bound {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x^2 ≤ a*x+b^2) : x ≤ a+b := by
  by_contra! hx
  nlinarith [mul_pos (by linarith : 0 < x-a-b) (by linarith : 0 < x+b)]

theorem band_upper {x y w d : ℝ} (hx : |x-w| ≤ d)
    (hy : |y-w| ≤ d) : |x-y| ≤ 2*d := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem remove_low {x y b e : ℝ} (hx : b ≤ x) (hy : |y| ≤ e)
    (he : 2*e ≤ b) : b/2 ≤ x-y := by linarith [(abs_le.mp hy).2]

theorem integrated_lower {j t s c : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (h : c/t ≤ j) : c*s ≤ s*j*t := by
  rw [div_le_iff₀ ht] at h
  nlinarith [mul_le_mul_of_nonneg_left h hs]

theorem positive_min {n : ℕ} {a : ℕ → ℝ} {v : ℝ}
    (h : ∀ i ∈ Finset.range n, v ≤ a i) :
    (n:ℝ)*v ≤ ∑ i ∈ Finset.range n, a i := by
  have g := Finset.sum_le_sum h
  simpa using g

theorem amplitude_square {x b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : x ≤ b) : x^2 ≤ b := by nlinarith

theorem weighted_flux {v a b : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (h : v*a ≤ b) : v*a^2 ≤ b := by
  nlinarith [mul_le_mul_of_nonneg_left (show a^2 ≤ a by nlinarith) hv]

theorem grid_charge {j c n k b : ℝ} (h : n*c ≤ j)
    (hf : |j-k*b| ≤ 1) : n*c-1 ≤ k*b := by linarith [(abs_le.mp hf).2]


theorem filtered_cut {A : Type*} [Ring A] (r a q f : A)
    (left : r*a=1) (right : a*r=1) :
    f*(r*(a*q-q*a)*r)*f=f*(q*r-r*q)*f := by
  rw [paired_resolvents r a q left right]

theorem telescope_cuts {A : Type*} [Ring A] (r a p q : A)
    (left : r*a=1) (right : a*r=1) :
    r*(a*q-q*a)*r-r*(a*p-p*a)*r=(q-p)*r-r*(q-p) := by
  rw [paired_resolvents r a q left right, paired_resolvents r a p left right,
      sub_mul, mul_sub]
  abel

theorem low_zero {A : Type*} [Ring A] (h q e d : A)
    (hl : e*h=d*e) (hr : h*e=e*d) (hc : d*(e*q*e)=(e*q*e)*d) :
    e*(q*h-h*q)*e=0 := by
  rw [mul_sub, sub_mul, ← mul_assoc e q h, mul_assoc (e*q) h e,
      hr, ← mul_assoc e h q, hl, mul_assoc d e q, mul_assoc d (e*q) e,
      ← mul_assoc (e*q) e d, hc]
  exact sub_self _

theorem centered {x y w : ℝ} : (x-w)-(y-w)=x-y := by ring

theorem near_upper {d v m : ℝ} (h : |d| ≤ v) (hm : |m| ≤ 1) :
    |d*m| ≤ v := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hm).trans h

end Packet39
end
