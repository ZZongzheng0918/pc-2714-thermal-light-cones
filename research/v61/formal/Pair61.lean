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

/- Finite estimates used in research note 61. -/
noncomputable section
namespace Joint61

theorem displacement_shift {A : Type*} [Ring A] (u v c f : A) (h : u*v = 1) :
    u*c-f*v = u*c-u*(v*f)*v := by
  rw [← mul_assoc u v f, h, one_mul]

theorem opposite_leading (a b c : ℝ) : (a+b)-(-a+c) = 2*a+(b-c) := by ring

theorem truncation_loss (x y e : ℝ) (h : |x-y| ≤ e) :
    |x| ≤ |y| + e := by
  have ha := abs_add_le (x-y) y
  rw [sub_add_cancel] at ha
  linarith

theorem four_groups (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

theorem four_absorption (a b c d m e : ℝ)
    (h : a^2+b^2+c^2+d^2 ≤ m+e) : (a+b+c+d)^2 ≤ 4*m+4*e := by
  linarith [four_groups a b c d]

theorem bin_split (a b : ℝ) : (a-b)^2 ≤ 2*a^2+2*b^2 := by
  nlinarith [sq_nonneg (a+b)]

theorem signed_balance (a b h : ℝ) :
    (a-h*b)^2 + (h*a-b)^2 =
      (1+h^2)*(a^2+b^2)-4*h*a*b := by ring

theorem detailed_mass (u h : ℝ) (hh : 0 ≤ h) :
    u/(1+h)+h*(u/(1+h)) = u := by
  have ht : 0 < 1+h := by linarith
  field_simp

theorem product_energy (u v z : ℝ) (h : u^2+v^2 ≤ z) :
    2*|u*v| ≤ z := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|u|-|v|), sq_abs u, sq_abs v]

theorem group_dual {ι : Type*} (s : Finset ι) (a : ι → ℝ) (r : ℝ)
    (hr : 0 < r) (h : ∑ i ∈ s, (a i)^2 = r^2) :
    ∑ i ∈ s, (a i / r)*a i = r := by
  calc
    _ = ∑ i ∈ s, (a i)^2/r := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i ∈ s, (a i)^2)/r := by rw [Finset.sum_div]
    _ = r := by rw [h]; field_simp

theorem unit_coefficients {ι : Type*} (s : Finset ι) (a : ι → ℝ) (r : ℝ)
    (hr : 0 < r) (h : ∑ i ∈ s, (a i)^2 = r^2) :
    ∑ i ∈ s, (a i/r)^2 = 1 := by
  simp_rw [div_pow]
  rw [← Finset.sum_div, h]
  exact div_self (by positivity)

theorem finite_square {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (r : ℝ) :
    0 ≤ r^2 * (∑ i ∈ s, (a i)^2) - 2*r*(∑ i ∈ s, a i*b i) +
         ∑ i ∈ s, (b i)^2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  nlinarith [sq_nonneg (r*a i-b i)]

theorem finite_dual_bound {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (h : ∑ i ∈ s, (a i)^2 = 1) :
    (∑ i ∈ s, a i*b i)^2 ≤ ∑ i ∈ s, (b i)^2 := by
  have e := finite_square s a b (∑ i ∈ s, a i*b i)
  rw [h] at e
  linarith

theorem weighted_absorb (x a b y : ℝ) (ha : 0 ≤ a)
    (hx : |x| ≤ b) (hy : a*b ≤ y) : a*|x| ≤ y :=
  le_trans (mul_le_mul_of_nonneg_left hx ha) hy

theorem common_time (x y t r : ℝ) (h : |x-y| ≤ t) (hr : 0 < r) :
    |x/r-y/r| ≤ t/r := by
  rw [← sub_div, abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right h hr.le

theorem mass_one (a : ℝ) : (1+a)-a=1 := by ring

theorem signed_comparison (a m p q : ℝ) (h : m ≤ (1+a)*p-a*q) :
    a*(q-p) ≤ p-m := by linarith

theorem oscillation (p q a z : ℝ) (ha : 0 < a)
    (hp : a*(p-q) ≤ z) (hq : a*(q-p) ≤ z) : |p-q| ≤ z/a := by
  rw [abs_le]
  constructor
  · rw [neg_le, le_div_iff₀ ha]; linarith
  · rw [le_div_iff₀ ha]; linarith

theorem minimum_power (m p y t z : ℝ) (hm : m ≤ p)
    (hy : 0 ≤ y) (ht : y ≤ t) (hp : p ≤ y*t+z) :
    m ≤ t^2+z ∧ p ≤ t^2+z := by
  have h := mul_le_mul_of_nonneg_right ht (le_trans hy ht)
  constructor <;> linarith

theorem cutoff_cost (q θ : ℝ) (hq : 0 < q) :
    q*min 1 (θ/q) ≤ θ := by
  have h := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (θ/q)) hq.le
  calc
    _ ≤ q*(θ/q) := h
    _ = θ := by field_simp

theorem active_min (p z t : ℝ)
    (h : z ≤ p*t) : min p z ≤ p*min 1 t := by
  rcases le_total t 1 with ht|ht
  · rw [min_eq_right ht]; exact le_trans (min_le_right _ _) h
  · rw [min_eq_left ht, mul_one]; exact min_le_left _ _

theorem geometric_budget (u z r : ℝ) (hu : u ≤ z*r) (hz : z ≤ 1)
    (hr : 0 ≤ r) : u ≤ r := by nlinarith

theorem conditional_rejection (w p a b c : ℝ)
    (hw : p ≤ w) (ha : 0 ≤ a) (hb : b ≤ a*p) (hc : c ≤ b) :
    c ≤ a*w := by linarith [mul_le_mul_of_nonneg_left hw ha]

theorem three_errors (a b c : ℝ) : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]

theorem heavy_tail (q θ J e : ℝ) (hq : q ≤ θ) (hJ : 0 ≤ J)
    (h : e ≤ J*q) : e ≤ J*θ := by linarith [mul_le_mul_of_nonneg_left hq hJ]

theorem cross_cap (a b t : ℝ) (ht : 0 ≤ t) (ha : |a| ≤ t) (hb : |b| ≤ t) :
    |a*b| ≤ t^2 := by
  rw [abs_mul, pow_two]
  exact mul_le_mul ha hb (abs_nonneg b) ht

theorem selected_sign (a : ℝ) (ha : a ≠ 0) :
    (a / |a|)*a = |a| := by
  rw [div_mul_eq_mul_div, div_eq_iff (abs_ne_zero.mpr ha)]
  nlinarith [sq_abs a]

theorem terminal_contradiction (v k C R : ℝ) (hc : 0 ≤ C)
    (hk : k ≤ R) (h : v ≤ C*(1+k)) : v ≤ C*(1+R) := by
  nlinarith

theorem list_error (P q a : ℝ) (h : P ≤ q + a) (ha : a ≤ P/2) :
    P/2 ≤ q := by linarith

theorem norm_compare (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2+y^2 ≤ (x+y)^2 := by nlinarith

theorem common_receiver (a b d x : ℝ) (ha : b ≤ a) (hb : a ≤ b+d)
    (hl : 4*b+9*d ≤ 4*x) (hr : 4*x ≤ 4*b+11*d) (hd : 0 < d) :
    a+d < x ∧ x < a+3*d := by constructor <;> linarith

theorem whole_cell (a b d x y : ℝ) (ha : b ≤ a) (hb : a ≤ b+d)
    (hl : 4*b+9*d ≤ 4*x) (hr : 4*y ≤ 4*b+11*d) (hd : 0 < d)
    (h : y ≤ a+2*d ∨ a+2*d ≤ x) :
    (a+d < x ∧ y ≤ a+2*d) ∨ (a+2*d ≤ x ∧ y < a+3*d) := by
  rcases h with h | h
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

theorem coefficient_lower (x y b : ℝ) (hx : 0 ≤ x) (hb : b ≤ 1/2)
    (hm : x+y+b = 1) : 1/2 ≤ 2*x+y := by linarith

theorem cell_product {A : Type*} [Ring A] (a b c d : A) :
    (b-a)*(d-c) = (b*d-b)-(b*c-b)-(a*d-a)+(a*c-a) := by
  noncomm_ring

theorem receiver_lower (u v w : ℝ) (h : v ≤ u+w) (hv : 0 ≤ v) :
    v^2/2-w^2 ≤ u^2 := by nlinarith [sq_nonneg (u-w)]

theorem restore_packet (a b g err : ℝ) (hb : a-b ≤ err)
    (ha : 2*g ≤ a) (he : err ≤ g) : g ≤ b := by linarith

theorem disjoint_factor (m d u c : ℝ) (hd : 0 < d) (hm : 0 < m)
    (hu : c*d/m ≤ u) : c ≤ u*(m/d) := by
  rw [div_le_iff₀ hm] at hu
  rw [← mul_div_assoc, le_div_iff₀ hd]
  exact hu

theorem phase_gain (v z a : ℝ) (h : v^2 ≥ a-z) :
    (2*v)^2 ≥ 4*a-4*z := by linarith

theorem square_array {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (h : ∀ i ∈ s, y i ≤ x i) :
    ∑ i ∈ s, y i ≤ ∑ i ∈ s, x i :=
  Finset.sum_le_sum h

theorem lower_transfer (a b e : ℝ) (h : |a-b| ≤ e) :
    b-e ≤ a := by linarith [(abs_le.mp h).1]


/- Under an explicit bound on the total of every disjoint packing, construct
   a discrete measure dominating all interval weights. We record the endpoints
   of successive disjoint intervals and allow gaps. -/
inductive Pack (w : ℕ → ℕ → ℝ) : ℕ → ℝ → Prop
| empty (k : ℕ) : Pack w k 0
| extend {l a r : ℕ} {z : ℝ} (h : Pack w l z) (h1 : l < a) (h2 : a ≤ r) :
    Pack w r (z + w l a)

theorem interval_measure (w : ℕ → ℕ → ℝ) (N : ℕ) (B : ℝ)
    (hpos : ∀ l a, l < a → a ≤ N → 0 ≤ w l a)
    (hb : ∀ r ≤ N, ∀ z, Pack w r z → z ≤ B) :
    ∃ m : ℕ → ℝ, (∀ i < N, 0 ≤ m i) ∧ (∑ i ∈ Finset.range N, m i) ≤ B ∧
      ∀ l a, l < a → a ≤ N →
      w l a ≤ (∑ i ∈ Finset.range a, m i) - ∑ i ∈ Finset.range l, m i := by
  let P (r : ℕ) := {z : ℝ | Pack w r z}
  have ne (r : ℕ) : (P r).Nonempty := ⟨0, Pack.empty r⟩
  have bdd (r : ℕ) (h : r ≤ N) : BddAbove (P r) := ⟨B, fun _ hz => hb r h _ hz⟩
  let F (r : ℕ) := sSup (P r)
  have inc (l a : ℕ) (hla : l < a) (ha : a ≤ N) : w l a ≤ F a - F l := by
    have h : F l ≤ F a - w l a := by
      apply csSup_le (ne l)
      intro z hz
      apply le_sub_iff_add_le.mpr
      exact le_csSup (bdd a ha) (show Pack w a (z + w l a) from
        Pack.extend hz hla le_rfl)
    linarith
  let m (i : ℕ) := F (i+1)-F i
  have total (a : ℕ) : ∑ i ∈ Finset.range a, m i = F a - F 0 := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [m]
      ring
  refine ⟨m, ?_, ?_, ?_⟩
  · intro i hi
    exact (hpos i (i+1) (Nat.lt_succ_self i) hi).trans
      (inc i (i+1) (Nat.lt_succ_self i) hi)
  · rw [total]
    have h0 : 0 ≤ F 0 := le_csSup (bdd 0 (Nat.zero_le _)) (Pack.empty 0)
    have hN : F N ≤ B := csSup_le (ne N) (fun _ hz => hb N le_rfl _ hz)
    linarith
  · intro l a hla ha
    rw [total, total]
    linarith [inc l a hla ha]

theorem gate_density (s f b x K : ℝ) (hb : 0 < b)
    (h : (x*b)^2 ≤ K^2*s*f*b^2) : x^2 ≤ K^2*s*f := by
  apply le_of_mul_le_mul_right _ (pow_pos hb 2)
  rw [← mul_pow]
  exact h

theorem local_receiver (x m y c u : ℝ) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (h : x*m ≤ y) (hs : y^2 ≤ c*m*u) (hp : 0 < m) :
    x^2*m ≤ c*u := by
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (x*m)^2 := by ring
    _ ≤ y^2 := pow_le_pow_left₀ (mul_nonneg hx hm) h 2
    _ ≤ _ := by nlinarith

theorem allocate (z f p q : ℝ) (h : f*p+q ≠ 0) :
    z/(f*p+q)*f*p + z/(f*p+q)*q = z := by
  field_simp

theorem retained_cells {ι : Type*} (s : Finset ι) (x b : ℝ)
    (v c : ι → ℝ) (hn : ∀ i ∈ s, 0 ≤ c i) (hx : 0 ≤ x) (h : 2*x*b ≤ ∑ i ∈ s, v i)
    (hc : ∑ i ∈ s, c i ≤ b) :
    x*b ≤ ∑ i ∈ s, (if v i ≥ x*c i then v i else 0) := by
  have h1 : ∑ i ∈ s, v i ≤
      ∑ i ∈ s, ((if v i ≥ x*c i then v i else 0)+x*c i) := by
    apply Finset.sum_le_sum
    intro i hi
    split
    · linarith [mul_nonneg hx (hn i hi)]
    · linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  nlinarith

theorem time_margin (s s' r r' v err : ℝ)
    (hv : 0 ≤ v) (h : v*(1+r) ≤ s)
    (ha : s-err ≤ s') (hb : r' ≤ r+err)
    (hr : 0 ≤ r) (he : (2+v)*err ≤ v) :
    v/2*(1+r') ≤ s' := by nlinarith

end Joint61
end

#print axioms Joint61.displacement_shift
#print axioms Joint61.opposite_leading
#print axioms Joint61.truncation_loss
#print axioms Joint61.four_groups
#print axioms Joint61.four_absorption
#print axioms Joint61.bin_split
#print axioms Joint61.signed_balance
#print axioms Joint61.detailed_mass
#print axioms Joint61.product_energy
#print axioms Joint61.group_dual
#print axioms Joint61.unit_coefficients
#print axioms Joint61.finite_square
#print axioms Joint61.finite_dual_bound
#print axioms Joint61.weighted_absorb
#print axioms Joint61.common_time
#print axioms Joint61.mass_one
#print axioms Joint61.signed_comparison
#print axioms Joint61.oscillation
#print axioms Joint61.minimum_power
#print axioms Joint61.cutoff_cost
#print axioms Joint61.active_min
#print axioms Joint61.geometric_budget
#print axioms Joint61.conditional_rejection
#print axioms Joint61.three_errors
#print axioms Joint61.heavy_tail
#print axioms Joint61.cross_cap
#print axioms Joint61.selected_sign
#print axioms Joint61.terminal_contradiction
#print axioms Joint61.list_error
#print axioms Joint61.norm_compare
#print axioms Joint61.common_receiver
#print axioms Joint61.whole_cell
#print axioms Joint61.coefficient_lower
#print axioms Joint61.cell_product
#print axioms Joint61.receiver_lower
#print axioms Joint61.restore_packet
#print axioms Joint61.disjoint_factor
#print axioms Joint61.phase_gain
#print axioms Joint61.square_array
#print axioms Joint61.lower_transfer
#print axioms Joint61.interval_measure
#print axioms Joint61.gate_density
#print axioms Joint61.local_receiver
#print axioms Joint61.allocate
#print axioms Joint61.retained_cells
#print axioms Joint61.time_margin
