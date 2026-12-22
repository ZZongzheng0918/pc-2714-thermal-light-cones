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

/- Auxiliary finite identities and bounds for research note 51. -/
noncomputable section
namespace Joint51
open Finset

theorem position_ledger (b c m r x y g : ℝ)
    (before : x=b+r) (after : y+g=c+m) :
    y-x = c-b+m-r-g := by linarith

theorem time_ledger (n : ℕ) (e j m r g : ℕ → ℝ)
    (h : ∀ k < n, j k = e (k+1)-e k+m k-r k-g k) :
    (∑ k ∈ range n, j k) = e n - e 0 +
      (∑ k ∈ range n, m k) - (∑ k ∈ range n, r k) - ∑ k ∈ range n, g k := by
  calc
    _ = ∑ k ∈ range n, (e (k+1)-e k+m k-r k-g k) :=
      sum_congr rfl (fun k hk => h k (mem_range.mp hk))
    _ = _ := by rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_range_sub]

theorem threshold_low (w q : ℝ) (h : w < q) :
    max (w-q) 0 + (if w ≥ q then q else 0) = 0 := by
  rw [max_eq_right (by linarith : w-q ≤ 0), ite_eq_right (not_le.mpr h)]
  ring

theorem threshold_high (w q : ℝ) (h : w ≥ q) :
    max (w-q) 0 + (if w ≥ q then q else 0) = w := by
  rw [max_eq_left (by linarith : 0 ≤ w-q), ite_eq_left h]
  ring

theorem threshold_identity (w q : ℝ) :
    max (w-q) 0 + (if w ≥ q then q else 0) = if w ≥ q then w else 0 := by
  by_cases h : w ≥ q
  · exact (threshold_high w q h).trans (ite_eq_left h).symm
  · exact (threshold_low w q (lt_of_not_ge h)).trans (ite_eq_right h).symm

theorem zero_squeeze (j a f e : ℝ)
    (hl : f-e ≤ j) (hu : a ≤ f+e) :
    a-j ≤ 2*e := by linarith

theorem removed_count (a : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (a (i+1)-a i)) = a n - a 0 := by
  exact sum_range_sub a n

theorem rounding_mean (r q k : ℝ) (h : q=k+r) :
    (1-r)*k+r*(k+1)=q := by rw [h]; ring

theorem periodic_center (m q h c : ℝ) :
    (m-q)*h-(m-q)*c = (m-q)*(h-c) := by ring

theorem integrated_tail (n : ℕ) (p w l : ℕ → ℝ)
    (h : ∀ i < n, l i = w i) :
    (∑ i ∈ range n, (p i*w i)*l i) = ∑ i ∈ range n, p i * w i ^ 2 := by
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi)]
  ring

theorem reverse_position {R : Type*} [Ring R] (a u w : R)
    (h : u*w=1) (k : w*u=1) :
    (w*a*u-a)*w= -w*(u*a*w-a) := by
  have h1 : w*a*u*w=w*a := by rw [mul_assoc (w*a),h,mul_one]
  have h2 : w*u*a*w=a*w := by rw [k,one_mul]
  rw [sub_mul,h1,neg_mul,mul_sub,← mul_assoc w (u*a),← mul_assoc w u,k,one_mul]
  noncomm_ring

theorem positive_split (x : ℝ) :
    (max x 0)^2+(max (-x) 0)^2=x^2 := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith : 0 ≤ -x)]
    ring
  · rw [max_eq_left h,max_eq_right (by linarith : -x ≤ 0)]
    ring

theorem symmetrized_integral (p n g e : ℝ)
    (h : g=p+n) (k : p-n ≤ e) (l : n-p ≤ e) :
    -e ≤ 2*p-g ∧ 2*p-g ≤ e := by constructor <;> linarith

theorem derivative_bracket {R : Type*} [Ring R] (a b c : R) :
    -a*b+c-(b-a*b)=c-b := by noncomm_ring

theorem binary_gradient {R : Type*} [Ring R] (r q a b c : R)
    (h : r*r+q*q=1) :
    r*(a-r*c)+q*(b-q*c)=r*a+q*b-c := by
  have k := congrArg (fun u => u*c) h
  rw [one_mul] at k
  rw [mul_sub,mul_sub,← mul_assoc r r,← mul_assoc q q]
  have t : r*r*c+q*q*c=c := by rw [← add_mul]; exact k
  rw [show r*a-r*r*c+(q*b-q*q*c)=r*a+q*b-(r*r*c+q*q*c) by noncomm_ring, t]

theorem entropy_normalization (d a b u v w : ℝ) :
    (a+v)+(b+w)-(d+u)=(a+b-d)-(u-v-w) := by ring

theorem keep_rejection (d f g c : ℝ)
    (h : f+g-d ≤ c) : f ≤ d+c-g := by linarith

theorem local_charge (a b a₁ b₁ a₂ b₂ c e : ℝ)
    (h : a₁+a₂-a ≤ e) (k : b-b₁-b₂ ≤ e) (r : a₂-b₂ ≥ -c) :
    a₁-b₁ ≤ a-b+2*e+c := by linarith

theorem lost_square_sum (n : ℕ) (m e : ℕ → ℝ)
    (h : ∀ i < n, m (i+1)+e i^2 = m i) :
    (∑ i ∈ range n, e i^2)=m 0-m n := by
  calc
    _ = ∑ i ∈ range n, (m i - m (i+1)) := by
      apply sum_congr rfl
      intro i hi
      linarith [h i (mem_range.mp hi)]
    _ = _ := by
      have t := sum_range_sub m n
      rw [sum_sub_distrib] at t ⊢
      linarith

theorem future_jump (a b g h : ℝ) : (b+h)-(a+g)=(b-a)+(h-g) := by ring

theorem future_bound (a b g h r p : ℝ) (k : b-a ≤ p)
    (l : h-g ≤ r*p) : b+h-(a+g) ≤ (1+r)*p := by linarith

theorem future_telescope (n : ℕ) (c d : ℕ → ℝ)
    (h : ∀ i < n, c (i+1)-c i ≤ d i) :
    c n ≤ c 0 + ∑ i ∈ range n, d i := by
  have m : (∑ i ∈ range n, (c (i+1)-c i)) ≤ ∑ i ∈ range n, d i :=
    sum_le_sum fun i hi => h i (mem_range.mp hi)
  rw [sum_range_sub] at m
  linarith

theorem density_jump (w r a b : ℝ) (h : b-a ≥ w*r) (k : w*r ≥ 8) :
    b-a-2 ≥ w*r/2 := by linarith

theorem shell_price (r d : ℝ) (hr : r ≠ 0) (hd : d ≠ 0) :
    d^2*(r/d)*r/r^4 = (d/r)/r := by field_simp

theorem exponent_restart :
    ((7:ℝ)/8)/8+5/8-7/8= -9/64 := by ring

theorem smooth_price :
    3*((1:ℝ)/32)-1/8= -1/32 := by ring

theorem strip_removal (a b c j : ℝ) (h : j=a+b) (k : a ≤ c) :
    j-c ≤ b := by linarith

theorem region_triangle (c s m u : ℝ)
    (h : c ≤ s + m + u) (hs : s ≤ c/4) (hm : m ≤ c/4) :
    c/2 ≤ u := by linarith

theorem square_remainder (v u e : ℝ)
    (h : 0 ≤ v) (k : v/2 ≤ u) (l : u^2 ≤ e) :
    v^2 ≤ 4*e := by
  nlinarith [mul_nonneg (sub_nonneg.mpr k) (show 0 ≤ u+v/2 by linarith)]

theorem first_lag (u v r s : ℝ) : u*v-r*s=(u-r)*v+r*(v-s) := by ring

theorem two_phase {R : Type*} [Ring R] (a b c : R) :
    a*(b*c-c*b)*a=a*b*c*a-a*c*b*a := by noncomm_ring

theorem speed_subtraction (a b h s : ℝ) :
    (b-a)-h*s = (b-(a+h*s)) := by ring

theorem past_band {R : Type*} [Ring R] (p f : R) :
    1 - f*(1-p) = p+(1-f)-(1-f)*p := by noncomm_ring

theorem split_near {R : Type*} [Ring R] (p c : R) :
    p=p*(1-c)+p*c := by noncomm_ring

theorem left_shell {R : Type*} [Ring R] (p c : R) :
    p-c=p*(1-c)-(1-p)*c := by noncomm_ring

theorem right_shell {R : Type*} [Ring R] (p c : R) :
    p-c=(1-c)*p-c*(1-p) := by noncomm_ring

theorem future_insertion {R : Type*} [Ring R] (x v u s t : R) :
    v*u*x-v*s*u*t*x=v*(1-s)*u*x+v*s*u*(1-t)*x := by noncomm_ring

theorem square_comm {R : Type*} [Ring R] (a p : R) :
    a*a*p-p*(a*a)=(a*p-p*a)*a+(a*p-p*a)*a+
       (a*(a*p-p*a)-(a*p-p*a)*a) := by noncomm_ring

theorem jacobi_pair {R : Type*} [Ring R] (z y p : R) :
    z*(y*p-p*y)-(y*p-p*y)*z =
      (z*y-y*z)*p-p*(z*y-y*z)+(y*(z*p-p*z)-(z*p-p*z)*y) := by noncomm_ring

theorem distance_powers :
    ((7:ℝ)/8)-1-1/3= -11/24 := by ring

theorem omitted_powers :
    2*((1:ℝ)/3)+1/4-1= -1/12 := by ring

theorem far_cost (d r h l : ℝ) (hd : d ≠ 0) (hh : h ≠ 0) :
    d/r*(h/d)*(d^2*l/h^2) = (d/r)*(d*l/h) := by
  by_cases hr : r = 0
  · simp [hr]
  · field_simp

theorem near_cost (d r w n t : ℝ) (hd : d ≠ 0) (hr : r ≠ 0) :
    d/r^2*(w/d)*n*d*t = d/r*(w/r)*n*t := by field_simp

theorem gate_exponents (u a p : ℝ) (h : p>9+4*a+u) :
    6+2*a+u-p+2*a < -3 := by linarith



end Joint51
end

#print axioms Joint51.position_ledger
#print axioms Joint51.time_ledger
#print axioms Joint51.threshold_low
#print axioms Joint51.threshold_high
#print axioms Joint51.threshold_identity
#print axioms Joint51.zero_squeeze
#print axioms Joint51.removed_count
#print axioms Joint51.rounding_mean
#print axioms Joint51.periodic_center
#print axioms Joint51.integrated_tail
#print axioms Joint51.reverse_position
#print axioms Joint51.positive_split
#print axioms Joint51.symmetrized_integral
#print axioms Joint51.derivative_bracket
#print axioms Joint51.binary_gradient
#print axioms Joint51.entropy_normalization
#print axioms Joint51.keep_rejection
#print axioms Joint51.local_charge
#print axioms Joint51.lost_square_sum
#print axioms Joint51.future_jump
#print axioms Joint51.future_bound
#print axioms Joint51.future_telescope
#print axioms Joint51.density_jump
#print axioms Joint51.shell_price
#print axioms Joint51.exponent_restart
#print axioms Joint51.smooth_price
#print axioms Joint51.strip_removal
#print axioms Joint51.region_triangle
#print axioms Joint51.square_remainder
#print axioms Joint51.first_lag
#print axioms Joint51.two_phase
#print axioms Joint51.speed_subtraction
#print axioms Joint51.past_band
#print axioms Joint51.split_near
#print axioms Joint51.left_shell
#print axioms Joint51.right_shell
#print axioms Joint51.future_insertion
#print axioms Joint51.square_comm
#print axioms Joint51.jacobi_pair
#print axioms Joint51.distance_powers
#print axioms Joint51.omitted_powers
#print axioms Joint51.far_cost
#print axioms Joint51.near_cost
#print axioms Joint51.gate_exponents
