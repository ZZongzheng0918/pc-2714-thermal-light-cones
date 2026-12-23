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

/- Finite deductions for the signed row and conditional shell argument.
   The analytical estimates in the paper are hypotheses, not axioms. -/
noncomputable section
namespace Joint62

theorem split_left {A : Type*} [Ring A] (l m a : A) :
    m*(a-l)-(m-l) = -m*(1-a)+(1-m)*l := by noncomm_ring

theorem split_right {A : Type*} [Ring A] (l m a : A) :
    (1-m)*(a-l)-(a-m) = m*(1-a)-(1-m)*l := by noncomm_ring

theorem partition_identity {A : Type*} [Ring A] (a m : A) :
    a-(m*a*m+(1-m)*a*(1-m)) = m*a*(1-m)+(1-m)*a*m := by noncomm_ring

theorem preserve_squares (l r x y c e : ℝ)
    (hl : |x-l| ≤ c*e) (hr : |y-r| ≤ c*e) :
    |x+y-(l+r)| ≤ 2*c*e := by
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hl).1,(abs_le.mp hl).2,
                            (abs_le.mp hr).1,(abs_le.mp hr).2]

theorem persist_sign (j a x b : ℝ) (hj : 4*x*b ≤ a)
    (he : |j-a| ≤ a/2) : 2*x*b ≤ j := by
  linarith [(abs_le.mp he).1]

theorem positive_width (j a x : ℝ) (h : 2*x ≤ a) (he : |j-a| ≤ x) :
    x ≤ j := by linarith [(abs_le.mp he).1]

theorem failed_sign_cost (a e : ℝ) (h : ¬ e ≤ a/2) : a ≤ 2*e := by linarith

theorem small_mass (e h : ℝ) (he : 2*h < e) : e ≤ 2*|e-h| := by
  linarith [le_abs_self (e-h)]

theorem receiver_cap (j v K b H e C : ℝ) (hj : 0 < j)
    (hK : 0 < K) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (h : j^2 ≤ C*e*b) (he : e ≤ 2*H) (hbad : K*H < v*j) :
    K*j ≤ 2*C*v*b := by
  apply le_of_mul_le_mul_right _ hj
  calc
    _ = K*j^2 := by ring
    _ ≤ K*(C*e*b) := mul_le_mul_of_nonneg_left h hK.le
    _ = C*b*(K*e) := by ring
    _ ≤ C*b*(2*(v*j)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc hb)
      nlinarith
    _ = _ := by ring

theorem assign_one_row {α : Type*} (s : Finset α) (p m : α → ℝ) (j H : ℝ)
    (hh : H = ∑ i ∈ s, p i*m i) (hn : H ≠ 0) :
    (∑ i ∈ s, p i*(j*m i/H)) = j := by
  calc
    _ = ∑ i ∈ s, (j/H)*(p i*m i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (j/H)*H := by rw [← Finset.mul_sum, ← hh]
    _ = j := div_mul_cancel₀ _ hn

theorem bound_charge (v K j H m : ℝ) (hh : 0 < H)
    (hm : 0 ≤ m) (h : v*j ≤ K*H) : v*(j*m/H) ≤ K*m := by
  rw [← mul_div_assoc, div_le_iff₀ hh]
  nlinarith [mul_le_mul_of_nonneg_right h hm]

theorem all_rows {α β : Type*} (s : Finset α) (t : Finset β)
    (p : α → ℝ) (j : β → ℝ) (a : β → α → ℝ)
    (h : ∀ r ∈ t, ∑ z ∈ s, p z*a r z = j r) :
    (∑ z ∈ s, p z*(∑ r ∈ t, a r z)) = ∑ r ∈ t, j r := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl h

theorem keep_large_labels {α : Type*} (s : Finset α) (p gain : α → ℝ)
    (w : ℝ) (hw : 0 ≤ w) (hp : ∀ i ∈ s, 0 ≤ p i)
    (h : ∑ i ∈ s, p i ≤ 1)
    (hbig : 2*w ≤ ∑ i ∈ s, p i*gain i) :
    w ≤ ∑ i ∈ s, (if gain i ≥ w then p i*gain i else 0) := by
  have step : ∑ i ∈ s, p i*gain i ≤
      ∑ i ∈ s, ((if gain i ≥ w then p i*gain i else 0)+w*p i) := by
    apply Finset.sum_le_sum
    intro i hi
    split
    · linarith [mul_nonneg hw (hp i hi)]
    · nlinarith [hp i hi]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at step
  nlinarith

theorem quadratic_energy {α : Type*} (s : Finset α) (a m : α → ℝ)
    (v c K : ℝ) (hv : 0 ≤ v) (h : c*v ≤ ∑ i ∈ s, a i)
    (hh : ∀ i ∈ s, v*a i ≤ K*m i) :
    c*v^2 ≤ K*∑ i ∈ s, m i := by
  have he := Finset.sum_le_sum hh
  rw [← Finset.mul_sum, ← Finset.mul_sum] at he
  nlinarith [mul_le_mul_of_nonneg_left h hv]

theorem quadratic_count {α : Type*} (s : Finset α) (m : α → ℝ)
    (v c K C : ℝ) (hk : 0 ≤ K) (h : c*v^2 ≤ K*∑ i ∈ s, m i)
    (hc : ∀ i ∈ s, m i ≤ C) :
    c*v^2 ≤ K*((s.card : ℝ)*C) := by
  have step : ∑ i ∈ s, m i ≤ ∑ _i ∈ s, C := Finset.sum_le_sum hc
  rw [Finset.sum_const, nsmul_eq_mul] at step
  exact h.trans (mul_le_mul_of_nonneg_left step hk)

theorem label_count {α : Type*} (s : Finset α) (mass : α → ℝ) (u w : ℝ)
    (h : w ≤ ∑ i ∈ s, mass i) (hu : ∀ i ∈ s, mass i ≤ u) :
    w ≤ (s.card : ℝ)*u := by
  have hb : ∑ i ∈ s, mass i ≤ ∑ _i ∈ s, u := Finset.sum_le_sum hu
  simpa using h.trans hb

theorem disjoint_targets (x d D y z : ℝ) (hd : 0 < d) (h : 8*d ≤ D)
    (hy : y ≤ x+4*d) (hz : x+D ≤ z) : y < z := by linarith

theorem shell_sum {α β : Type*} (s : Finset α) (t : Finset β)
    (k : α → β → ℝ) (D : β → ℝ) (C : ℝ)
    (hd : ∀ i ∈ t, 0 ≤ D i) (hk : ∀ i ∈ t, ∑ j ∈ s, k j i ≤ C) :
    (∑ j ∈ s, ∑ i ∈ t, k j i*D i) ≤ C*∑ i ∈ t, D i := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hk i hi) (hd i hi)

theorem shell_persistence (a b e u v : ℝ) (h : u*v^2 ≤ a)
    (he : |a-b| ≤ e) (hs : 2*e ≤ u*v^2) :
    u*v^2/2 ≤ b := by linarith [(abs_le.mp he).2]

theorem kinematic_current {A : Type*} [Ring A] (p b c t : A)
    (hb : p*b-b*p = t*b) (hc : p*c-c*p = -t*c) :
    p*(b+c)-(b+c)*p = t*(b-c) := by
  calc
    _ = (p*b-b*p)+(p*c-c*p) := by noncomm_ring
    _ = _ := by rw [hb,hc]; noncomm_ring

theorem prune_rows {α : Type*} (s : Finset α) (j b e H : α → ℝ)
    (C v K B : ℝ) (hc : 0 ≤ C) (hv : 0 ≤ v) (hk : 0 < K)
    (hj : ∀ i ∈ s, 0 < j i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (ht : ∀ i ∈ s, e i ≤ 2*H i) (hs : ∀ i ∈ s, (j i)^2 ≤ C*e i*b i)
    (hbb : ∑ i ∈ s, b i ≤ B) :
    K*(∑ i ∈ s, j i) ≤
      K*(∑ i ∈ s, (if v*j i ≤ K*H i then j i else 0)) + 2*C*v*B := by
  have h : (∑ i ∈ s, K*j i) ≤
      ∑ i ∈ s, (K*(if v*j i ≤ K*H i then j i else 0)+2*C*v*b i) := by
    apply Finset.sum_le_sum
    intro i hi
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hb i hi))
    · rename_i hx
      rw [mul_zero, zero_add]
      exact receiver_cap _ _ _ _ _ _ _ (hj i hi) hk (hb i hi) hc (hs i hi)
        (ht i hi) (lt_of_not_ge hx)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbb (by positivity)))

theorem modular_ratio (q : ℝ) (hq : 0 < q) :
    1-(1-q)/(1+q) = (1+(1-q)/(1+q))*q := by
  have h : 1+q ≠ 0 := by linarith
  field_simp
  ring

theorem commuted_gibbs {A : Type*} [Ring A] (s f w b : A)
    (h : (s-f)*w = w*(s+f)) :
    (s-f)*(b*w)-(b*w)*(s+f) = ((s-f)*b-b*(s-f))*w := by
  calc
    _ = (s-f)*(b*w)-b*(w*(s+f)) := by rw [mul_assoc b w (s+f)]
    _ = _ := by rw [← h]; noncomm_ring

theorem two_sides {A : Type*} [Ring A] (a b l r u v : A) :
    2*(a*u-b*v)-((a-l)-(b+r))*(u+v) =
      (a+b)*(u-v)+(l+r)*(u+v) := by noncomm_ring

theorem cancel_rotations (x y u v : ℝ) :
    (x+y)*(u+v)-(x-y)*(u-v) = 2*(x*v+y*u) := by ring

theorem signed_discard (j k h : ℝ) (hs : k < j/2) :
    j ≤ 2*(|k-h|+|j-h|) := by
  linarith [neg_le_abs (k-h),le_abs_self (j-h)]

theorem same_outcome {α : Type*} (s : Finset α) (x y e : α → ℝ)
    (B K : ℝ) (h : ∀ i ∈ s, x i ≤ K*y i+e i)
    (h1 : B ≤ ∑ i ∈ s, x i) (h2 : ∑ i ∈ s, e i ≤ B/2) :
    B/2 ≤ K*∑ i ∈ s, y i := by
  have ha := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at ha
  linarith

theorem charge_tail {α : Type*} (s : Finset α) (p gain : α → ℝ)
    (w v M : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hp : ∀ i ∈ s, 0 ≤ p i)
    (h : ∑ i ∈ s, p i ≤ 1) (hbig : 2*w ≤ ∑ i ∈ s, p i*gain i)
    (hcap : ∀ i ∈ s, v*gain i ≤ M) :
    v*w ≤ M*∑ i ∈ s, (if gain i ≥ w then p i else 0) := by
  have hh := keep_large_labels s p gain w hw hp h hbig
  apply (mul_le_mul_of_nonneg_left hh hv).trans
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases ht : gain i ≥ w
  · simp only [ite_eq_left ht]
    nlinarith [mul_le_mul_of_nonneg_left (hcap i hi) (hp i hi)]
  · simp [ht]

theorem restricted_mean {α : Type*} (s : Finset α) (p gain cost : α → ℝ)
    (w v K : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hp : ∀ i ∈ s, 0 ≤ p i)
    (h : ∑ i ∈ s, p i ≤ 1) (hbig : 2*w ≤ ∑ i ∈ s, p i*gain i)
    (hcap : ∀ i ∈ s, w ≤ gain i → v*gain i ≤ K*cost i) :
    v*w ≤ K*∑ i ∈ s, (if gain i ≥ w then p i*cost i else 0) := by
  have hh := keep_large_labels s p gain w hw hp h hbig
  apply (mul_le_mul_of_nonneg_left hh hv).trans
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases ht : gain i ≥ w
  · simp only [ite_eq_left ht]
    nlinarith [mul_le_mul_of_nonneg_left (hcap i hi ht) (hp i hi)]
  · simp [ht]

end Joint62
end
#print axioms Joint62.split_left
#print axioms Joint62.split_right
#print axioms Joint62.partition_identity
#print axioms Joint62.preserve_squares
#print axioms Joint62.persist_sign
#print axioms Joint62.positive_width
#print axioms Joint62.failed_sign_cost
#print axioms Joint62.small_mass
#print axioms Joint62.receiver_cap
#print axioms Joint62.assign_one_row
#print axioms Joint62.bound_charge
#print axioms Joint62.all_rows
#print axioms Joint62.keep_large_labels
#print axioms Joint62.quadratic_energy
#print axioms Joint62.quadratic_count
#print axioms Joint62.label_count
#print axioms Joint62.disjoint_targets
#print axioms Joint62.shell_sum
#print axioms Joint62.shell_persistence
#print axioms Joint62.kinematic_current
#print axioms Joint62.prune_rows
#print axioms Joint62.modular_ratio
#print axioms Joint62.commuted_gibbs
#print axioms Joint62.two_sides
#print axioms Joint62.cancel_rotations
#print axioms Joint62.signed_discard
#print axioms Joint62.same_outcome
#print axioms Joint62.charge_tail
#print axioms Joint62.restricted_mean
