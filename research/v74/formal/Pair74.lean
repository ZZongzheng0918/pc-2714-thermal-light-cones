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

import Mathlib.Basic.Complex.Basic

/- Auxiliary algebra for the positive subspace selection, physical
   marginals, cut tests and signed delays. The analytic arguments are in the paper. -/
noncomputable section
namespace Joint74
section Algebra
variable {A : Type*} [Ring A]

theorem selection_complement (b p : A) :
    b*b-b*p*b=b*(1-p)*b := by noncomm_ring

theorem projected_score (b p h : A) :
    (b*p)*h*(p*b)=b*(p*h*p)*b := by noncomm_ring

theorem split_covariance (b p q : A) :
    b*(p+q)*b=b*p*b+b*q*b := by noncomm_ring

theorem orthogonal_loss (h p : A) :
    h-p*h*p=(1-p)*h+p*h*(1-p) := by noncomm_ring

theorem rectangle (a b c d p q : A) :
    p*(a*b-c*d)*q=(p*a)*(b*q)-(p*c)*(d*q) := by noncomm_ring

theorem triangular_difference (a b : A) :
    (a-b)-(b-a)=a+a-(b+b) := by noncomm_ring

theorem pulse_difference (a b c d : A) :
    a*b-c*d=(a-c)*b+c*(b-d) := by noncomm_ring

theorem prefix_defect (g u p : A) (h : g*u=1) :
    g*p*u-1= -g*(1-p)*u := by
  have h1 : -g*(1-p)*u=g*p*u-g*u := by noncomm_ring
  rw [h1,h]

theorem covariance_pullback (x y a b : A) :
    (a*y*b)*(a*x*b)=a*(y*(b*a)*x)*b := by noncomm_ring

theorem suffix_square (s a b t : A) :
    (s*a*t)*(s*b*t)=s*(a*(t*s)*b)*t := by noncomm_ring

theorem leakage_projection (u v f p : A) :
    (1-p)*(u*f*v)*(1-p)=u*f*v-p*u*f*v-u*f*v*p+p*u*f*v*p := by noncomm_ring

theorem signed_grid (u v a b c : A) :
    u*(a-b)*v + u*(b-c)*v=u*(a-c)*v := by noncomm_ring

theorem shift_edge (a b c d : A) :
    (a-b)-(c-d)=(a-c)-(b-d) := by noncomm_ring

theorem gram_inverse (p h g : A) (h1 : g*h=1) :
    p*g*h=p := by rw [mul_assoc,h1,mul_one]

theorem two_slot_contrast (a b c d : A) :
    (a+c)*(b+d)-(a-c)*(b-d)=a*d+a*d+c*b+c*b := by noncomm_ring
theorem modular_transfer (a b c d x y z : A) (h : b*c=1) :
    (a*x*b)*(c*z*b)*(c*y*d)=a*(x*z*y)*d := by
  calc
    _ = a*x*(b*c)*z*(b*c)*y*d := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem modular_wrong_factor (a b c d x y z : A) (h : b*c=1) :
    (a*x*b)*(a*z*b)*(c*y*d)=a*x*(b*a)*z*y*d := by
  calc
    _ = a*x*(b*a)*z*(b*c)*y*d := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem coefficient_recovery (u d z : A) (h : u*d=1) :
    u*(d*z)=z := by rw [← mul_assoc,h,one_mul]

theorem asymmetric_pullback (c s x b : A) (h : s*b=1) :
    c*(s*x*s)*b=(c*s)*x := by
  calc
    _ = c*s*x*(s*b) := by noncomm_ring
    _ = _ := by rw [h,mul_one]
end Algebra

theorem score_trade (g e d b h : ℝ)
    (hp : h ≤ g-e-d-b) (hg : g ≤ 1) (hd : 0 ≤ d) (hb : 0 ≤ b) :
    e ≤ 1-h := by linarith

theorem density_retained (s x y z c : ℝ) (a : 3*c/4 ≤ s)
    (b : x ≤ c/16) (h : y ≤ c/16) (k : z ≤ c/4) :
    3*c/8 ≤ s-x-y-z := by linarith

theorem early_middle (a q e c : ℝ) (h : c ≤ a) (t : a ≤ 4*e+2*q)
    (d : 4*e ≤ c/2) : c/4 ≤ q := by linarith

theorem scalar_square (x y : ℝ) :
    (x+y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x-y)]

theorem three_pieces (x y z : ℝ) :
    (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]

theorem rank_charge (r u s : ℝ) (h : r*u ≤ s) :
    s+r*u ≤ 2*s := by linarith

theorem mass_test (q a b c : ℝ) (h : c ≤ q) (t : q ≤ a+b) (s : b ≤ c/2) :
    c/2 ≤ a := by linarith

theorem relative_gap (p e c : ℝ) (h : c*p ≤ e) (hc : 0<c) :
    p ≤ e/c := (le_div_iff₀ hc).2 (by rwa [mul_comm])

theorem density_sum (d a c s : ℝ) (h : d ≤ a*c) (k : c ≤ s) (p : 0 ≤ a) :
    d ≤ a*s := le_trans h (mul_le_mul_of_nonneg_left k p)

theorem projection_angle (x y e : ℝ) (a : 1 ≤ x+y) (b : y ≤ e) :
    1-e ≤ x := by linarith

theorem hinge_dual (f g a h : ℝ) (p : f+g-a ≤ h) :
    f-(a-g) ≤ h := by linarith

theorem finite_difference (a b c : ℝ) : (a-b)-(c-b)=a-c := by ring

theorem triangle_interior (t d T : ℝ) :
    (1-(t-d)/T)-(1-(t+d)/T)=2*d/T := by ring

theorem triangle_origin (t d T : ℝ) :
    (1-(t+d)/T)+(1-(d-t)/T)=2-2*d/T := by ring

theorem triangle_charge (x y z c : ℝ)
    (h : c ≤ x) (a : y ≤ c/4) (b : z ≤ c/4) :
    c/2 ≤ x-y-z := by linarith

theorem curvature_gain (t d : ℝ) :
   ((t+d)^2-(t-d)^2)/2=2*t*d := by ring

theorem soft_opposition (l r e : ℝ) (a : l+r ≤ e) (b : 2*e ≤ l) :
    r ≤ -l/2 := by linarith

theorem double_slot (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by nlinarith [sq_nonneg (a-b)]

theorem thermal_deficit (s b e k : ℝ) (h : k ≤ s-b*e) :
    b*e+k ≤ s := by linarith

theorem product_damping (t : ℝ) :
    1-(1-t)^2 ≤ 2*t := by nlinarith [sq_nonneg t]

theorem push_cost (e x p q : ℝ) (h : e ≤ x*p) (a : p ≤ q) (b : 0 ≤ x) :
    e ≤ x*q := le_trans h (mul_le_mul_of_nonneg_left a b)

theorem discrete_speed (x y a t : ℝ) :
    (x-y)*a/t=x*a/t-y*a/t := by ring

theorem grid_speed (x y : ℝ) : (x-y)+(y-x)=0 := by ring

theorem moment_lower (q m t : ℝ) (p : q ≤ m+t) (a : t ≤ q/2) :
    q/2 ≤ m := by linarith

theorem displacement_cutoff (r b x : ℝ) (h : r ≤ b+x) (g : b ≤ 1/4) (p : 1 ≤ r) :
    3/4 ≤ x := by linarith

theorem discrete_alias (u a b : ℂ) : u*(a-b)=u*a-u*b := by ring

theorem phase_center (x a b : ℂ) :
    (x-a)-(x-b)=b-a := by ring
end Joint74
end
#print axioms Joint74.selection_complement
#print axioms Joint74.projected_score
#print axioms Joint74.split_covariance
#print axioms Joint74.orthogonal_loss
#print axioms Joint74.rectangle
#print axioms Joint74.triangular_difference
#print axioms Joint74.pulse_difference
#print axioms Joint74.prefix_defect
#print axioms Joint74.covariance_pullback
#print axioms Joint74.suffix_square
#print axioms Joint74.leakage_projection
#print axioms Joint74.signed_grid
#print axioms Joint74.shift_edge
#print axioms Joint74.gram_inverse
#print axioms Joint74.two_slot_contrast
#print axioms Joint74.modular_transfer
#print axioms Joint74.modular_wrong_factor
#print axioms Joint74.coefficient_recovery
#print axioms Joint74.asymmetric_pullback
#print axioms Joint74.score_trade
#print axioms Joint74.density_retained
#print axioms Joint74.early_middle
#print axioms Joint74.scalar_square
#print axioms Joint74.three_pieces
#print axioms Joint74.rank_charge
#print axioms Joint74.mass_test
#print axioms Joint74.relative_gap
#print axioms Joint74.density_sum
#print axioms Joint74.projection_angle
#print axioms Joint74.hinge_dual
#print axioms Joint74.finite_difference
#print axioms Joint74.triangle_interior
#print axioms Joint74.triangle_origin
#print axioms Joint74.triangle_charge
#print axioms Joint74.curvature_gain
#print axioms Joint74.soft_opposition
#print axioms Joint74.double_slot
#print axioms Joint74.thermal_deficit
#print axioms Joint74.product_damping
#print axioms Joint74.push_cost
#print axioms Joint74.discrete_speed
#print axioms Joint74.grid_speed
#print axioms Joint74.moment_lower
#print axioms Joint74.displacement_cutoff
#print axioms Joint74.discrete_alias
#print axioms Joint74.phase_center
