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

/- Auxiliary algebra for the local and long-time estimates. -/
noncomputable section
namespace Joint77
open Finset

theorem skew (a b x y : ℝ) :
    (a*x+b*y)^2+(a*y-b*x)^2=(a^2+b^2)*(x^2+y^2) := by ring

theorem binary_mix (a b : ℝ) : (a-b)/2 + (b-a)/2=0 := by ring

theorem low_sub (a b c : ℝ) (h : b ≤ a) (g : a ≤ c) : b ≤ c := le_trans h g

theorem mass_high (p m k r : ℝ) (h : 0 < r)
    (hr : r * (p - m) ≤ k) : p ≤ k/r + m := by
  have : p-m ≤ k/r := (le_div_iff₀ h).mpr (by linarith)
  linarith

theorem both_high (p m k r : ℝ) (hr : 0 ≤ r)
    (g : m ≤ p/2) (h : r*(p-m) ≤ k) : r*p/2 ≤ k := by
  nlinarith [mul_le_mul_of_nonneg_left g hr]

theorem marked (u v a b : ℝ) (hu : u ≤ a) (hv : v ≤ b) :
    u+v ≤ a+b := by linarith

theorem double_error (x y : ℝ) : (x+y)^2 ≤ 2*x^2+2*y^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem gate (p q e : ℝ) (h : p ≤ q+e) (g : q+e ≤ 0) : p ≤ 0 := by linarith

theorem hotspot (r s f : ℝ) (h : r/2 ≤ s+f) (g : s ≤ 3*r/8) :
    r/8 ≤ f := by linarith

theorem zerocost (x a c : ℝ) (h : a ≤ x/4) (g : c ≤ x/4) : a+c ≤ x/2 := by
  linarith

theorem recover (x y e m : ℝ) (hm : 0 ≤ m) (h : x ≤ m*y) (g : y ≤ e) :
    x ≤ m*e := le_trans h (mul_le_mul_of_nonneg_left g hm)

theorem leak (x y z u v : ℝ) (hx : 0 ≤ x)
    (h : u ≤ x) (g : v ≤ y) (hv : 0 ≤ v) (hz : z ≤ u*v) : z ≤ x*y := by
  exact le_trans hz (mul_le_mul h g hv hx)

theorem prob_scaled (p a e : ℝ) (hp : 0 ≤ p) (ha : a ≤ e) :
    p*a ≤ p*e := mul_le_mul_of_nonneg_left ha hp

theorem signed_primitive (a b c : ℝ) : a-b+b-c=a-c := by ring

theorem anti_pair (a b c : ℝ) : c*a+(-c)*b=c*(a-b) := by ring

theorem first_fail (a b c : ℝ) :
    1-a*b*c=(1-a)+a*(1-b)+a*b*(1-c) := by ring

theorem dual_small (x d k : ℝ) (hd : 0 < d)
    (h : x ≤ d * (k / d)) : x ≤ k := by
  have he : d * (k/d) = k := by field_simp
  rwa [he] at h

theorem average_two (x y : ℝ) : (x+y)^2/4 ≤ (x^2+y^2)/2 := by
  nlinarith [sq_nonneg (x-y)]

theorem regularize (p d r x : ℝ) (h : p = d*r) :
    p+d*x=d*(r+x) := by rw [h]; ring

theorem negative_part (p q t : ℝ) (ht : 0 ≤ t) (h : p ≤ q) :
    t*p-t*q ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left h ht]

theorem fitted (q p g t : ℝ) (h : q-t*g ≤ p) : q ≤ p+t*g := by linarith

theorem likelihood (x y e a : ℝ) (h : x-a*y ≤ e) (g : a*y ≤ 1)
    (h0 : e ≤ 0) : x ≤ 1 := by linarith

theorem binary_price (x y p t : ℝ) (h : 0 < t)
    (g : x ≤ y+p) : x/t ≤ y/t + p/t := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right g h.le

theorem minpair (x p q e f : ℝ) (h : x ≤ p+e) (g : x ≤ q+f)
    (he : 0 ≤ e) (hf : 0 ≤ f) : x ≤ min p q + e + f := by
  rcases le_total p q with hp | hq
  · rw [min_eq_left hp]; linarith
  · rw [min_eq_right hq]; linarith

theorem cut_collect (x y z w a b : ℝ) :
    x*a+y*(b-a)+z*(w-b)=(x-y)*a+(y-z)*b+z*w := by ring

theorem half_life (x y p : ℝ) (h : x ≤ p/2) (g : p ≤ x+y) :
    p/2 ≤ y := by linarith

theorem degree_count (j k m : ℕ) (h : j ≤ k) (g : k ≤ m) : j+k ≤ 2*m := by
  linarith

theorem source_split {R : Type} [Ring R] (a b c : R) :
    (a-b)*c-c*(a-b)=(a*c-c*a)-(b*c-c*b) := by noncomm_ring

theorem source_move {R : Type} [Ring R] (a b c : R) :
    a*(b*c)-b*(a*c)=(a*b-b*a)*c := by noncomm_ring

theorem comm_inverse {R : Type} [Ring R] (a b c : R) (h : b*c=1) :
    a-b*a*c=(a*b-b*a)*c := by rw [sub_mul,mul_assoc a,h,mul_one]

theorem crossed {R : Type} [Ring R] (a b c : R) :
    (a+b)*c*(a+b)-a*c*a-b*c*b=a*c*b+b*c*a := by noncomm_ring

theorem shift {R : Type} [Ring R] (u v a b : R) (h : u*v=1) :
    u*(v*a-b)=a-u*b := by rw [mul_sub,← mul_assoc,h,one_mul]

theorem emitted {R : Type} [Ring R] (u v x y : R) :
    u*x-y+u*(v-x)=u*v-y := by noncomm_ring

theorem tiled {R : Type} [Ring R] (u a b c : R) :
    u*(a-b)+u*(b-c)=u*(a-c) := by noncomm_ring

theorem positive_split {R : Type} [Ring R] (u x y : R) :
    (x+y)*u*(x+y)-x*u*x=x*u*y+y*u*x+y*u*y := by noncomm_ring

theorem nested {R : Type} [Ring R] (p q : R) (h : p*p=p) :
    p*(p*q)=p*q := by rw [← mul_assoc,h]

theorem shadow {R : Type} [Ring R] (a b p : R) :
    a*b-a*p*b=a*(1-p)*b := by noncomm_ring

theorem tel_pair {R : Type} [Ring R] (a b c d : R) :
    a*(b-c)+(a-d)*c=a*b-d*c := by noncomm_ring

theorem window_scale (u : ℝ) (h : 1 ≤ u) :
    (1+u)^2 ≤ 4*u^2 := by nlinarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ u)]

theorem delayed_derivative (u : ℝ) (h : 0 < u) :
    (1/u^6)/(1/u^3)+1/u^3=2/u^3 := by field_simp; ring

theorem window_integral (u : ℝ) (h : 0 < u) :
    (2*u)*(1/u^3)=2/u^2 := by field_simp

theorem selected_mass (x y s : ℝ) (h : x ≤ s/4) (g : s-x ≤ 2*y) :
    3*s/8 ≤ y := by linarith

theorem gram_bound (p n x y c : ℝ) (h : p*n ≤ x) (g : x ≤ y)
    (hy : p*y ≤ c) (hp : 0 ≤ p) : p^2*n ≤ c := by
  have a := mul_le_mul_of_nonneg_left (le_trans h g) hp
  nlinarith

theorem controlled_word {R : Type} [Ring R] (p u v : R)
    (hp : p*p=p) (hu : u*u=1) (hv : v*v=1) (ha : u*p=p*u) (hb : v*p=p*v) :
    (p*u+(1-p)*v)*(p*u+(1-p)*v)=1 := by
  have x : p*u*(p*u)=p := by
    rw [← mul_assoc, mul_assoc p u p, ha, ← mul_assoc p p u, hp, mul_assoc, hu, mul_one]
  have y : (1-p)*v*((1-p)*v)=1-p := by
    have q : (1-p)*(1-p)=1-p := by
      rw [sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero]
    have r : v*(1-p)=(1-p)*v := by rw [mul_sub,mul_one,hb,sub_mul,one_mul]
    rw [← mul_assoc, mul_assoc (1-p) v (1-p), r, ← mul_assoc (1-p) (1-p) v, q, mul_assoc, hv, mul_one]
  have z : p*u*((1-p)*v)=0 := by
    rw [← mul_assoc, mul_sub, mul_one, mul_assoc, ha, ← mul_assoc p p u, hp, sub_self, zero_mul]
  have w : (1-p)*v*(p*u)=0 := by
    rw [← mul_assoc, mul_assoc (1-p) v p, hb, ← mul_assoc (1-p) p v, sub_mul,one_mul,hp,sub_self,zero_mul,zero_mul]
  rw [add_mul,mul_add,mul_add,x,y,z,w]
  noncomm_ring

end Joint77
end
#print axioms Joint77.skew
#print axioms Joint77.binary_mix
#print axioms Joint77.low_sub
#print axioms Joint77.mass_high
#print axioms Joint77.both_high
#print axioms Joint77.marked
#print axioms Joint77.double_error
#print axioms Joint77.gate
#print axioms Joint77.hotspot
#print axioms Joint77.zerocost
#print axioms Joint77.recover
#print axioms Joint77.leak
#print axioms Joint77.prob_scaled
#print axioms Joint77.signed_primitive
#print axioms Joint77.anti_pair
#print axioms Joint77.first_fail
#print axioms Joint77.dual_small
#print axioms Joint77.average_two
#print axioms Joint77.regularize
#print axioms Joint77.negative_part
#print axioms Joint77.fitted
#print axioms Joint77.likelihood
#print axioms Joint77.binary_price
#print axioms Joint77.minpair
#print axioms Joint77.cut_collect
#print axioms Joint77.half_life
#print axioms Joint77.degree_count
#print axioms Joint77.source_split
#print axioms Joint77.source_move
#print axioms Joint77.comm_inverse
#print axioms Joint77.crossed
#print axioms Joint77.shift
#print axioms Joint77.emitted
#print axioms Joint77.tiled
#print axioms Joint77.positive_split
#print axioms Joint77.nested
#print axioms Joint77.shadow
#print axioms Joint77.tel_pair
#print axioms Joint77.window_scale
#print axioms Joint77.delayed_derivative
#print axioms Joint77.window_integral
#print axioms Joint77.selected_mass
#print axioms Joint77.gram_bound
#print axioms Joint77.controlled_word
