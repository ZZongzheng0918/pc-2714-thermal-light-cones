import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- Auxiliary results for note 55. -/
noncomputable section
namespace Joint55
open Finset

theorem cut_order {R : Type*} [Ring R] (P Q : R) :
    (1-P)*Q = Q - P*Q := by noncomm_ring

theorem order_residual (p q err₁ err₂ : ℝ) :
    (p+err₁)-(q+err₂) - (p-q) = err₁-err₂ := by ring

theorem center_both (l r a b c d : ℝ) :
    (a-l)*(d-r)-(b-l)*(c-r) = a*d-b*c-l*(d-c)+r*(b-a) := by ring

theorem interval_average (a b c d : ℝ) :
    a*d-b*c = (a+b)/2*(d-c)-(b-a)*((c+d)/2) := by ring

theorem divided_error (t eps b : ℝ) (hb : 0 < b)
    (h : |t| ≤ eps * b) : |t / b| ≤ eps := by
  rw [abs_div, abs_of_pos hb]
  exact (div_le_iff₀ hb).mpr h

def positive (θ x : ℝ) := max (x-θ) 0

theorem truncation (θ x : ℝ) (h : 0 ≤ x) (g : 0 ≤ θ) :
    0 ≤ x - positive θ x ∧ x - positive θ x ≤ θ := by
  unfold positive
  constructor
  · exact sub_nonneg.mpr (max_le (by linarith) h)
  · linarith [le_max_left (x-θ) (0:ℝ)]

theorem slope (θ x y : ℝ) (h : x < y) :
    0 ≤ (positive θ y - positive θ x)/(y-x) ∧
    (positive θ y - positive θ x)/(y-x) ≤ 1 := by
  unfold positive
  have hp : 0 < y-x := by linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr (max_le_max (by linarith) le_rfl)) hp.le
  · apply (div_le_iff₀ hp).mpr
    have u : max (y-θ) 0 ≤ max (x-θ) 0 + (y-x) := by
      apply max_le
      · linarith [le_max_left (x-θ) (0:ℝ)]
      · linarith [le_max_right (x-θ) (0:ℝ)]
    linarith

theorem truncate_identity (θ x y : ℝ) (h : x ≠ y) :
    (positive θ y - positive θ x)/(y-x)*(y-x) =
      positive θ y - positive θ x := by
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))

theorem threshold (θ x y : ℝ) (h : positive θ x ≠ positive θ y)
    (k : |x-y| ≤ θ/2) : θ/2 ≤ x ∧ θ/2 ≤ y := by
  obtain ⟨k₁,k₂⟩ := abs_le.mp k
  have p : θ < x ∨ θ < y := by
    by_contra hh
    have hx : x ≤ θ := le_of_not_gt (fun a => hh (Or.inl a))
    have hy : y ≤ θ := le_of_not_gt (fun a => hh (Or.inr a))
    apply h
    unfold positive
    rw [max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr hy)]
  rcases p with p|p <;> constructor <;> linarith

theorem mass_transfer (f p θ : ℝ) (l : θ/2 ≤ f) (u : f ≤ p+θ/4) :
    θ/4 ≤ p := by linarith

theorem block_replacement {R : Type*} [Ring R] (P J : R) :
    J - (1-P)*J*(1-P) = P*J + J*P - P*J*P := by noncomm_ring

theorem move_difference (wp wm f : ℝ) :
    wm*f - wp*f = -(wp-wm)*f := by ring

theorem kernel_swap (s w x y : ℝ) :
    s*(-w)-x+y = -(s*w-y+x) := by ring

theorem kernel_diagonal (s x : ℝ) :
    s*0-x+x = 0 := by ring

theorem kernel_axis (s w : ℝ) :
    s*(-w) - 0 + s*w = 0 := by ring

theorem sine_difference (sx cx sy cy : ℝ) (h : cx^2+sx^2=1) :
    2*sx*cx*(cy*cx+sy*sx) + (cx^2-sx^2)*(sy*cx-cy*sx) =
      sx*cy+cx*sy := by
  calc
    _ = (sx*cy+cx*sy)*(cx^2+sx^2) := by ring
    _ = _ := by rw [h,mul_one]

theorem axis_expansion (s c a t w fx fy : ℝ) :
    (s*a+c*t)*w-fy+fx = s*a*w+(c-1)*(t*w)+(t*w-fy)+fx := by ring

theorem three_strips (a b c : ℝ) :
    1-(1-a)*(1-b)*(1-c) = a+(1-a)*b+(1-a)*(1-b)*c := by ring

theorem inverse_test (x y k u v c : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x*u*c)*(y*v*c)*(k/(x*y)) = c^2*(u*v*k) := by field_simp

theorem perturbation {R : Type*} [Ring R] (X Y E F : R) :
    X*Y - (X-E)*(Y-F) = E*Y + X*F - E*F := by noncomm_ring

theorem linear_cost (v e f c : ℝ) :
    v*e*c + v*f*c + e*f*c = c*(v*(e+f)+e*f) := by ring

theorem stability (c v p q : ℝ) (hp : c*v^2 ≤ p)
    (he : |p-q| ≤ c*v^2/2) : c*v^2/2 ≤ q := by
  linarith [(abs_le.mp he).2]

theorem coordinate_drop (n : ℕ) (a z : ℕ → ℝ) :
    (∑ i ∈ range n, a i) - (∑ i ∈ range n, z i*a i) =
       ∑ i ∈ range n, (1-z i)*a i := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem grid_adjoint (a b : ℝ) : (1-a)-(1-b) = b-a := by ring

theorem right_boundary {R : Type*} [Ring R] (p a u d : R) :
    p*a*u*d = p*u*d + (p*a-p)*u*d := by noncomm_ring

theorem drop_short (total near scale : ℝ)
    (h : 2*scale ≤ total) (e : |near| ≤ scale) :
    scale ≤ total-near := by linarith [(abs_le.mp e).2]

theorem power_choice (p q v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : v^2 ≤ p*q) : v ≤ p ∨ v ≤ q := by
  by_contra hn
  have a : p < v := lt_of_not_ge (fun x => hn (Or.inl x))
  have b : q < v := lt_of_not_ge (fun x => hn (Or.inr x))
  have hv : 0 < v := lt_of_le_of_lt hp a
  have hh := mul_le_mul_of_nonneg_right a.le hq
  have hh' := mul_lt_mul_of_pos_left b hv
  linarith

theorem positive_cross (d x v : ℝ) (h : v^2 ≤ d+2*x)
    (hd : d ≤ v^2/2) : v^2/2 ≤ 2*x := by linarith

theorem tail_count (n : ℕ) (a b : ℕ → ℝ) (t : ℝ)
    (h : ∀ i, b i ≤ a i) (k : ∀ i, b i ≤ t) :
    (∑ i ∈ range n, b i) ≤ ∑ i ∈ range n, min t (a i) := by
  exact sum_le_sum fun i _ => le_min (k i) (h i)

theorem interlaced_order (b c d : ℝ) :
    b-d-(-c)+d = b+c := by ring

theorem earlier_lists (e f : ℝ) :
    e-f-e+f = 0 := by ring

theorem later_lists (e f : ℝ) :
    -e-(-e)-(-f)+(-f) = 0 := by ring

theorem buffered {R : Type*} [Ring R] (l r : R) :
    l+r*(1-l)+(1-r)*(1-l) = 1 := by noncomm_ring

theorem buffer_difference {R : Type*} [Ring R] (P Q : R) :
    Q*(1-P) = Q-P+(1-Q)*P := by noncomm_ring

theorem rank_budget (q m c : ℝ) (h : 0 < c)
    (cost : m*(c/2) ≤ c*q/8) : m ≤ q/4 := by
  apply le_of_mul_le_mul_left _ h
  linarith

theorem singular_remainder (q m k : ℝ) (h : q/2 ≤ m) (hk : k ≤ q/4) :
    q/4 ≤ m-k := by linarith

theorem amplification (q v s : ℝ) (h : 0 < q) :
    q/4 * (s*v^2/q) = s*v^2/4 := by
  have hq : q ≠ 0 := ne_of_gt h
  field_simp

end Joint55
end

#print axioms Joint55.cut_order
#print axioms Joint55.order_residual
#print axioms Joint55.center_both
#print axioms Joint55.interval_average
#print axioms Joint55.divided_error
#print axioms Joint55.truncation
#print axioms Joint55.slope
#print axioms Joint55.truncate_identity
#print axioms Joint55.threshold
#print axioms Joint55.mass_transfer
#print axioms Joint55.block_replacement
#print axioms Joint55.move_difference
#print axioms Joint55.kernel_swap
#print axioms Joint55.kernel_diagonal
#print axioms Joint55.kernel_axis
#print axioms Joint55.sine_difference
#print axioms Joint55.axis_expansion
#print axioms Joint55.three_strips
#print axioms Joint55.inverse_test
#print axioms Joint55.perturbation
#print axioms Joint55.linear_cost
#print axioms Joint55.stability
#print axioms Joint55.coordinate_drop
#print axioms Joint55.grid_adjoint
#print axioms Joint55.right_boundary
#print axioms Joint55.drop_short
#print axioms Joint55.power_choice
#print axioms Joint55.positive_cross
#print axioms Joint55.tail_count
#print axioms Joint55.interlaced_order
#print axioms Joint55.earlier_lists
#print axioms Joint55.later_lists
#print axioms Joint55.buffered
#print axioms Joint55.buffer_difference
#print axioms Joint55.rank_budget
#print axioms Joint55.singular_remainder
#print axioms Joint55.amplification
