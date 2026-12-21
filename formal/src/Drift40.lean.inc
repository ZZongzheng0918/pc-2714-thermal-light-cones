noncomputable section
namespace Drift40

theorem cut_defect {A : Type*} [Ring A] (p q : A) :
    (1-p)*(1-q)-(1-q)= -(p*(1-q)) := by
  rw [sub_mul, one_mul]
  abel

theorem reverse_defect {A : Type*} [Ring A] (p q : A) :
    (1-p)*(1-q)-(1-p)= -((1-p)*q) := by
  rw [mul_sub, mul_one]
  abel

theorem phase_cut {A : Type*} [Ring A] (p j : A) :
    (1-p)*j-j= -(p*j) := by rw [sub_mul, one_mul]; abel

theorem phase_sum {A : Type*} [Ring A] (z : A) (n : ℕ) :
    ∑ i ∈ Finset.range n, (z^(i+1)-z^i)=z^n-1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; abel

theorem product_expansion {A : Type*} [Ring A] (h s y : A) :
    h*(s*y)-s*(h*y)=(h*s-s*h)*y := by
  rw [sub_mul, mul_assoc, mul_assoc]

theorem variation_identity {A : Type*} [Ring A] (a h b : A) :
    a*(h*b-b*h)+(a*h-h*a)*(-b) = h*(a*b)-(a*b)*h := by
  simp only [mul_sub, sub_mul, mul_neg, mul_assoc]
  abel

theorem discrete_commutator {A : Type*} [Ring A] (u p q : A) :
    u*(p-q)-(p-q)*u=(u*p-p*u)-(u*q-q*u) := by
  rw [mul_sub, sub_mul]
  abel

theorem packet_difference {A : Type*} [Ring A] (u p q a b : A) :
    u*(p-q)-(a-b)*u=(u*p-a*u)-(u*q-b*u) := by
  rw [mul_sub, sub_mul]
  abel

theorem translated_edge {A : Type*} [Ring A] (z : A) (i d : ℕ) :
    z^(i+d+1)-z^(i+d)=(z^(i+1)-z^i)*z^d := by
  rw [sub_mul, ← pow_add, ← pow_add, show i+d+1=i+1+d by omega]

theorem telescoping {a : ℕ → ℝ} (n : ℕ) :
    ∑ i ∈ Finset.range n, (a (i+1)-a i)=a n-a 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem small_increment {a : ℕ → ℝ} {n : ℕ} {d : ℝ}
    (h : a n-a 0 < n*d) :
    ∃ i ∈ Finset.range n, a (i+1)-a i < d := by
  by_contra! bad
  have g := Finset.sum_le_sum bad
  rw [telescoping] at g
  simp at g
  linarith

theorem rayleigh_gain {x y b s : ℝ} (hs : 0 < s) (hy : -b*x ≤ y)
    (hx : 0 ≤ x) (hb : s*b ≤ 1) :
    s*x ≤ 2*s*x+s^2*y := by
  have p := mul_le_mul_of_nonneg_left hy (sq_nonneg s)
  have q := mul_le_mul_of_nonneg_left hb (mul_nonneg hs.le hx)
  nlinarith

theorem plateau {d x s : ℝ} (hx : 0 ≤ x)
    (hs : 0 < s) (hsmall : 2*d*s ≤ 1)
    (h : s*x ≤ d*(1+s^2*x)) : s*x ≤ 2*d := by
  have g := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hs.le hx)
  nlinarith

theorem cutoff_square {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    (x*y)^2 ≤ x*y^2 := by
  have h : x^2 ≤ x := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg y)]

theorem high_inverse {x y : ℝ} (hx : x ≠ 0) : x*((1-y)/x)=1-y :=
  mul_div_cancel₀ (1-y) hx

theorem positive_shift {x y : ℝ} (h : y ≤ x) :
    x^2-y^2=(x-y)*(x+y) ∧ 0 ≤ x-y := by
  constructor
  · ring
  · linarith

theorem small_quadratic {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x^2 ≤ a*x+b^2) : x ≤ a+b := by
  by_contra! k
  nlinarith [mul_pos (by linarith : 0<x-a-b) (by linarith : 0<x+b)]

theorem overlap_error (x y p : ℝ) : x+y-2*p=(y-x)+2*(x-p) := by ring

theorem normalize_window {x y z e : ℝ}
    (ha : |x-y| ≤ e) (hb : |y-z| ≤ e) : |x-z| ≤ 2*e := by
  have h := abs_add_le (x-y) (y-z)
  rw [sub_add_sub_cancel] at h
  linarith

theorem integrated_budget {n : ℕ} {x y : ℕ → ℝ} {a : ℝ}
    (h : ∑ i ∈ Finset.range n, y i < a * ∑ i ∈ Finset.range n, x i) :
    ∃ i ∈ Finset.range n, y i < a*x i := by
  by_contra! bad
  rw [Finset.mul_sum] at h
  exact (not_le.mpr h) (Finset.sum_le_sum bad)

theorem parallel_cost (x y : ℝ) : (x-y)^2 ≤ 2*(x^2+y^2) :=
  by nlinarith [sq_nonneg (x+y)]

theorem split_bound {a b c d : ℝ} (h : a^2+b^2 ≤ 1) (g : c^2+d^2 ≤ 1) :
    a*c+b*d ≤ 1 := by nlinarith [sq_nonneg (a-c),sq_nonneg (b-d)]

theorem grid_travel {x s v w : ℝ} (g : x ≤ s) (hv : 0 ≤ v)
    (hw : s*v ≤ w) : x*v ≤ w := (mul_le_mul_of_nonneg_right g hv).trans hw

theorem overlap_signal {p q e : ℝ} (hp : p+q=1) (hq : q ≤ e) :
    1-e ≤ p := by linarith

theorem high_tail {w d s : ℝ} (hd : 0 < d)
    (hw : d*w ≤ s) : w ≤ s/d := by rw [le_div_iff₀ hd]; nlinarith

theorem rounding_cost {x v t e : ℝ} (h : |x-t*v| ≤ e) (ht : 0 < t) :
    |x/t-v| ≤ e/t := by
  rw [show x/t-v=(x-t*v)/t by field_simp, abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right h ht.le

theorem lower_exit {p b t d : ℝ} (ht : 0 < t) (h : |p/t-b| ≤ d) :
    (b-d)*t ≤ p := by
  have a : b-d ≤ p/t := by linarith [(abs_le.mp h).1]
  exact (le_div_iff₀ ht).mp a

theorem ratio_limit {p b d : ℝ}
    (h : |p-b| ≤ d) : p ≤ b+d ∧ b ≤ p+d := by
  obtain ⟨x,y⟩ := abs_le.mp h
  constructor <;> linarith

end Drift40
end
