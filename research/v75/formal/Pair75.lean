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

/- Auxiliary algebra for the projected records, the history filters,
   and the control with an X-balanced word. Analytic bounds are separate. -/
noncomputable section
namespace Joint75
section Algebra
variable {A : Type*} [Ring A]

theorem q_p_zero (p : A) (h : p*p=p) : (1-p)*p=0 := by
  rw [sub_mul,one_mul,h,sub_self]

theorem p_q_zero (p : A) (h : p*p=p) : p*(1-p)=0 := by
  rw [mul_sub,mul_one,h,sub_self]

theorem projection_range (p b : A) (h : (1-p)*b*p=0) : p*b*p=b*p := by
  rw [sub_mul,one_mul,sub_mul] at h
  exact (sub_eq_zero.mp h).symm

theorem triangular (a b l : A) (h : (1-l)*b*l=0) :
    a*b*(a-l)=a*(1-l)*b-a*b*(1-a)+a*l*b*(1-l) := by
  calc
    _ = a*(1-l)*b-a*b*(1-a)+a*l*b*(1-l)-a*((1-l)*b*l) := by noncomm_ring
    _ = _ := by rw [h,mul_zero,sub_zero]

theorem heat_transfer (s b v p : A) (h : v*s=1) :
    s*b*v*(s*p)=s*(b*p) := by
  calc
    _ = s*b*(v*s)*p := by noncomm_ring
    _ = _ := by rw [h,mul_one,mul_assoc]

theorem path_swap (p q : A) : p-q=(1-q)-(1-p) := by noncomm_ring

theorem centered_derivative (u h v a : A) :
    u*(h*a-a*h)*v=u*h*a*v-u*a*h*v := by noncomm_ring

theorem spectral_split (p y : A) : p*y+(1-p)*y=y := by noncomm_ring

theorem branch_split (p y : A) : y-p*y=(1-p)*y := by noncomm_ring

theorem left_tail (b p f : A) : b*p*f=b*f-b*((1-p)*f) := by noncomm_ring

theorem weak_tail (b k y : A) : b*(1-k)*y=b*y-b*k*y := by noncomm_ring

theorem gram_shift (b p u v c : A) (h : v*u=1) (hp : p*p=p) :
    b*(u*p*v)*(u*p*v)*c=b*(u*p*v)*c := by
  calc
    _ = b*u*p*(v*u)*p*v*c := by noncomm_ring
    _ = b*u*(p*p)*v*c := by rw [h]; noncomm_ring
    _ = _ := by rw [hp]; noncomm_ring

theorem forward_telescope (a p q : A) (h : q*a=0) :
    1-(1-p)*a=1-a+(p-q)*a := by
  rw [sub_mul,one_mul,sub_mul,h]; noncomm_ring

theorem backward_telescope (p q : A) (h : p*p=p) :
    1-(1-p)*(1-q)=p+(1-p)*(q-p) := by
  rw [mul_sub (1-p) q p,q_p_zero p h]; noncomm_ring

theorem back_extend (p z t : A) :
    1-z*(1-p)*t=(1-z)+z*p+z*(1-p)*(1-t) := by noncomm_ring

theorem product_step (p t u : A) :
    (1-p)*t-u=(1-p)*(t-u)-p*u := by noncomm_ring

theorem weak_rejection (p t a : A) (h : p*t=0) :
    (a-p)*t=a*t := by rw [sub_mul,h,sub_zero]

theorem difference_three (a b c : A) :
    (c-b)+(b-a)=c-a := by noncomm_ring

theorem deriv_sandwich (q d : A) (h : d=d*q+q*d) (g : q*q=q) :
    q*d*q=0 := by
  have ht : q*d=q*d*q+q*d := by
    calc
      _ = q*(d*q+q*d) := by rw [← h]
      _ = q*d*q+q*q*d := by noncomm_ring
      _ = _ := by rw [g]
  exact add_right_cancel (show q*d*q+q*d=0+q*d by rw [zero_add];exact ht.symm)

theorem transport_generator (q d : A) (h : d=d*q+q*d) (g : q*q=q) :
    (d*q-q*d)*q=d*q := by
  rw [sub_mul,deriv_sandwich q d h g,sub_zero,mul_assoc,g]

theorem projection_transport (q d : A) (h : d=d*q+q*d) (g : q*q=q) :
    (d*q-q*d)*q-q*(d*q-q*d)=d := by
  calc
    _ = d*(q*q)-(q*d*q)+(q*q)*d-(q*d*q) := by noncomm_ring
    _ = _ := by rw [g,deriv_sandwich q d h g,sub_zero,sub_zero];exact h.symm

theorem nested_receiver (t p : A) (h : t*p=0) : t*(1-p)=t := by
  rw [mul_sub,mul_one,h,sub_zero]

theorem repeated_receiver (t p q : A) (h : t*p=0) (g : t*q=0) :
    t*((1-p)*(1-q))=t := by
  rw [← mul_assoc,nested_receiver t p h,nested_receiver t q g]

theorem marker_resolution (a b : A) :
    a+(1-a)*b+(1-a)*(1-b)=1 := by noncomm_ring

theorem swap_gram (u v x y : A) (h : v*u=1) :
    (u*x*v)*(u*y*v)=u*(x*y)*v := by
  calc
    _ = u*x*(v*u)*y*v := by noncomm_ring
    _ = _ := by rw [h];noncomm_ring

theorem word_square (a b : A) (ab : a*b=0) (ba : b*a=0) :
    (a+b)*(a+b)=a*a+b*b := by rw [add_mul,mul_add,mul_add,ab,ba,add_zero,zero_add]

theorem cut_switch (p q : A) (hp : p*p=p) (hq : q*q=q) :
    q-p=(1-p)*q+q*(1-p)-(q-p)*(q-p) := by
  have h : (q-p)*(q-p)=q*q-q*p-p*q+p*p := by noncomm_ring
  rw [h,hp,hq]
  noncomm_ring

theorem split_node (a b : A) (ha : a*a=a) : a*(a-b)-(1-a)*b=a-b := by
  rw [mul_sub,ha,sub_mul,one_mul]
  noncomm_ring

theorem wave_second_difference (u v w p q r : A) :
    u*p+v*q-2*w*r=(u+v-2*w)*r+w*(p+q-2*r)
        +(u-w)*(p-r)+(v-w)*(q-r) := by noncomm_ring

theorem power_error (x y b c : A) :
    x*b-y*c=(x-y)*c+x*(b-c) := by noncomm_ring

end Algebra

theorem union_slots (x y a b c : ℝ) (h : x ≤ a+c) (g : y ≤ b+c) :
    x+y ≤ a+b+2*c := by linarith

theorem score_cut (x y r k : ℝ) (h : r/2 ≤ x+y) (b : x ≤ r/8+k) :
    3*r/8-k ≤ y := by linarith

theorem clipped_mass (x a : ℝ) : x ≤ a + max (x-a) 0 := by
  linarith [le_max_left (x-a) (0 : ℝ)]

theorem missed_probability (p h l : ℝ) (hl : 0<l) (a : p*l ≤ h) :
    p ≤ h/l := (le_div_iff₀ hl).2 a

theorem entropy_loss (x h c : ℝ) (a : 1-x ≤ h) (b : x ≤ c) :
    1-h ≤ c := by linarith

theorem conditional_entropy (h u c m : ℝ) (a : h ≤ u+c) (b : m ≤ h) :
    m-c ≤ u := by linarith

theorem weighted_square (x y : ℝ) :
    (x+y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x-y)]

theorem frequency_window (x y h : ℝ) (a : h ≤ x+y) (b : y ≤ h/2) :
    h/2 ≤ x := by linarith

theorem pulse_cost (u x : ℝ) (a : 0<u) :
    2/u*u+2*u*u*x=2+2*u^2*x := by
  field_simp

theorem threshold_gain (e f x : ℝ) (h : x ≤ e-f/2) (g : 0 ≤ f) :
    x ≤ e := by linarith

theorem shell_interval (a b : ℝ) (h : 0<a) (g : b<a/8) :
    b < 2*(a/3) := by linarith

theorem shell_margin (a : ℝ) (h : 0<a) :
    a/8 < (2*1-1)*(a-a/8) := by linarith

theorem derivative_tail : (1:ℝ)/2 < 2/3 := by norm_num

theorem difference_formula (a b c t : ℝ) :
    -3*a+4*(a+b*t+c*t^2)-(a+b*(2*t)+c*(2*t)^2)=2*b*t := by ring

theorem endpoint_gain (x y z : ℝ) (h : x ≤ y+z) (k : z ≤ 1) :
    x-1 ≤ y := by linarith

theorem discarded_norm (x y e : ℝ) (a : x ≤ y+e) (b : 0 ≤ e) :
    x-2*e ≤ y := by linarith

theorem residual_charge (a b c d v : ℝ)
    (h : v ≤ a+b+c+d) (i : b ≤ 1) (j : c ≤ 1) (k : d ≤ 1) :
    v-3 ≤ a := by linarith

theorem balanced_pairs (m : ℝ) (h : 1<m) :
    (1/m)+(1-1/m)*(m/(2*(m-1)))=1/2+1/m := by
  have ha : m ≠ 0 := by linarith
  have hb : m-1 ≠ 0 := by linarith
  field_simp
  ring

theorem second_moment (w a : ℝ) (h : 1/2 ≤ w) (g : w ≤ a+(1-a)/4) :
    1/3 ≤ a := by linarith

theorem hit_weight (a b c : ℝ) (h : a+b=1) :
    a*c+b*c=c := by rw [← add_mul,h,one_mul]

theorem geometric_first_hit (a : ℝ) :
    a+(1-a)*a+(1-a)^2=1 := by ring

theorem upper_capacity (m x r : ℝ) (h : m ≤ x*r) (a : 0<r) :
    m/r ≤ x := (div_le_iff₀ a).2 h

theorem time_expense (x c w : ℝ) (a : 0 ≤ w) (b : x ≤ c) :
    w*x ≤ w*c := mul_le_mul_of_nonneg_left b a

theorem shared_delay (x y m n : ℝ) (h : x ≤ m) (k : y ≤ n) : x+y ≤ m+n :=
  add_le_add h k

theorem separation_loss (c v residual cost : ℝ) (a : c*v ≤ cost+residual)
    (b : cost ≤ c*v/2) : c*v/2 ≤ residual := by linarith

theorem probability_charge (u v : ℝ) (h : 0 ≤ u) (g : u ≤ v) :
    u^2 ≤ v^2 := by nlinarith

theorem triangle_weight (s t T : ℝ) (h : 0 < T) :
    (1-t/T)-(1-(t+s)/T)=s/T := by field_simp; ring

theorem cold_test (c v m k : ℝ) (hc : 0 ≤ c*v) (hk : 0 < k)
    (h : c*v ≤ k*m) : (c*v/k)^2 ≤ m^2 := by
  exact probability_charge _ _ (div_nonneg hc hk.le) ((div_le_iff₀ hk).2 (by linarith))

theorem scalar_rate (d u : ℝ) (hd : 0 < d) (hu : 0 < u) :
    d/(d*u^2)=1/u^2 := by field_simp


theorem weighted_position (r a b f g : ℝ) :
    r*(a-b)*r-(f-g)=((a*r^2-f)-(b*r^2-g)) := by ring

theorem flat_position (r a b t : ℝ) :
    r*(a-b)*r-((r^2*a+t)-(r^2*b+t))=0 := by ring

theorem split_position (x y z u v : ℝ) :
    x*(u-v)*y-z*(u-v)*z=(x-z)*(u-v)*y+z*(u-v)*(y-z) := by ring

theorem sparse_cost (a b L : ℝ) (h : 0 ≤ L) (g : a ≤ b) :
    L*a ≤ L*b := mul_le_mul_of_nonneg_left g h

theorem conditional_tail (M m k r : ℝ) (hm : 0 < M)
    (a : M*k ≤ m) (b : m ≤ r) : k ≤ r/M :=
  (le_div_iff₀ hm).2 (by linarith)

theorem cell_sign (x y a b c : ℝ) :
    ((a*x*x+b*y*y+2*c*x*y)+(a*x*x+b*y*y-2*c*x*y))/2=a*x^2+b*y^2 := by ring

theorem signed_error (p n b : ℝ) (a : p ≤ b) (g : -n ≤ b) :
    p-n ≤ 2*b := by linarith

theorem cell_lower (x y p : ℝ) (h : p ≤ x) (k : |x-y| ≤ p/2) :
    p/2 ≤ y := by
  have hk := (abs_le.mp k).2
  linarith

theorem cell_deficit (x y p : ℝ) (h : p ≤ x) :
    p-y ≤ |x-y| := by linarith [le_abs_self (x-y)]

theorem occupation (j c a b : ℝ) (h : 0 ≤ j) (g : j ≤ c*a*b) :
    j^2 ≤ c^2*a^2*b^2 := by
  have ht := probability_charge _ _ h g
  nlinarith

theorem cell_count (m C v : ℝ) (hp : 0 < v) (h : v*m ≤ C) :
    m ≤ C/v := (le_div_iff₀ hp).2 (by linarith)

end Joint75
end
#print axioms Joint75.q_p_zero
#print axioms Joint75.p_q_zero
#print axioms Joint75.projection_range
#print axioms Joint75.triangular
#print axioms Joint75.heat_transfer
#print axioms Joint75.path_swap
#print axioms Joint75.centered_derivative
#print axioms Joint75.spectral_split
#print axioms Joint75.branch_split
#print axioms Joint75.left_tail
#print axioms Joint75.weak_tail
#print axioms Joint75.gram_shift
#print axioms Joint75.forward_telescope
#print axioms Joint75.backward_telescope
#print axioms Joint75.back_extend
#print axioms Joint75.product_step
#print axioms Joint75.weak_rejection
#print axioms Joint75.difference_three
#print axioms Joint75.deriv_sandwich
#print axioms Joint75.transport_generator
#print axioms Joint75.projection_transport
#print axioms Joint75.nested_receiver
#print axioms Joint75.repeated_receiver
#print axioms Joint75.marker_resolution
#print axioms Joint75.swap_gram
#print axioms Joint75.word_square
#print axioms Joint75.cut_switch
#print axioms Joint75.split_node
#print axioms Joint75.wave_second_difference
#print axioms Joint75.power_error
#print axioms Joint75.union_slots
#print axioms Joint75.score_cut
#print axioms Joint75.clipped_mass
#print axioms Joint75.missed_probability
#print axioms Joint75.entropy_loss
#print axioms Joint75.conditional_entropy
#print axioms Joint75.weighted_square
#print axioms Joint75.frequency_window
#print axioms Joint75.pulse_cost
#print axioms Joint75.threshold_gain
#print axioms Joint75.shell_interval
#print axioms Joint75.shell_margin
#print axioms Joint75.derivative_tail
#print axioms Joint75.difference_formula
#print axioms Joint75.endpoint_gain
#print axioms Joint75.discarded_norm
#print axioms Joint75.residual_charge
#print axioms Joint75.balanced_pairs
#print axioms Joint75.second_moment
#print axioms Joint75.hit_weight
#print axioms Joint75.geometric_first_hit
#print axioms Joint75.upper_capacity
#print axioms Joint75.time_expense
#print axioms Joint75.shared_delay
#print axioms Joint75.separation_loss
#print axioms Joint75.probability_charge
#print axioms Joint75.triangle_weight
#print axioms Joint75.cold_test
#print axioms Joint75.scalar_rate
#print axioms Joint75.weighted_position
#print axioms Joint75.flat_position
#print axioms Joint75.split_position
#print axioms Joint75.sparse_cost
#print axioms Joint75.conditional_tail
#print axioms Joint75.cell_sign
#print axioms Joint75.signed_error
#print axioms Joint75.cell_lower
#print axioms Joint75.cell_deficit
#print axioms Joint75.occupation
#print axioms Joint75.cell_count
