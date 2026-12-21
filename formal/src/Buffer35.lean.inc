noncomputable section
namespace Buffer35

-- Cancellation, including the selected complement.
theorem difference_of_squares (x y : ℝ) :
    x^2-y^2 = (x+y)*(x-y) := by ring

theorem small_jump {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hd : |x-y| ≤ e) :
    |x^2-y^2| ≤ 2*e := by
  rw [difference_of_squares, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x+y)]
  exact mul_le_mul (by linarith) hd (abs_nonneg _) (by norm_num)

theorem complement_commutator {E : Type*} [AddCommGroup E]
    (S P : E →+ E) (x : E) :
    S (x-P x) - (S x-P (S x)) = P (S x)-S (P x) := by
  rw [map_sub]
  abel

theorem two_orders {E : Type*} [SeminormedAddCommGroup E]
    (x y : E) {e : ℝ} (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ e) :
    ‖x-y‖ ≤ 2*e := by
  exact (norm_sub_le x y).trans (by linarith)

theorem integrate_jumps (g : ℕ → ℝ) (n : ℕ) (r j : ℕ → ℝ)
    (h : ∀ i < n, r i+j i = g (i+1)-g i) :
    (∑ i ∈ Finset.range n, r i) + ∑ i ∈ Finset.range n, j i = g n-g 0 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_range_sub g n]
  exact Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

theorem drop_jumps {ι : Type*} (s : Finset ι) (j : ι → ℝ)
    {e : ℝ} (h : ∀ i ∈ s, |j i| ≤ e) :
    |∑ i ∈ s, j i| ≤ (s.card : ℝ)*e := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum h

theorem restore_probability {p a b e r : ℝ} (hp : 0 < p)
    (h : 1 ≤ r*p) (he : |a-b| ≤ e) :
    |a/p-b/p| ≤ r*e := by
  rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hn := le_trans (abs_nonneg _) he
  exact he.trans (by nlinarith [mul_le_mul_of_nonneg_right h hn])

theorem swap_ising (x y u v : ℝ) :
    y*u+x*v-(x*u+y*v) = -(x-y)*(u-v) := by ring

theorem budget_combination {x a b c : ℝ} (ha : x ≤ a) (hb : x ≤ c+b) :
    x ≤ min a (c+b) := le_min ha hb

-- Positive headroom for the loss of a small amount of tilt.
theorem geometric_closure {f a k : ℝ} (hf : 0 ≤ f) (hk : k ≤ 1/2)
    (h : f ≤ a+k*f) : f ≤ 2*a := by
  nlinarith

theorem tilt_spend {p d e : ℝ} {n : ℕ} (h : (n:ℝ)*d ≤ e) :
    p-e ≤ p-(n:ℝ)*d := by linarith

theorem block_count {t l n b : ℝ} (hl : 0 < l) (ht : t ≤ b*l)
    (hn : n ≤ 1+t/l) : n ≤ 1+b := by
  linarith [(div_le_iff₀ hl).mpr ht]

theorem block_log_cost {k c a : ℝ} (f : ℕ → ℝ)
    (h0 : f 0 ≤ a) (h : ∀ i : ℕ, f (i+1) ≤ f i + c) (n : ℕ)
    (hn : (n:ℝ)*c ≤ k) : f n ≤ a+k := by
  have hs : ∀ i : ℕ, f i ≤ a+(i:ℝ)*c := by
    intro i
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      push_cast
      linarith [h i]
  linarith [hs n]

theorem corridor_gap {p d : ℝ} (hp : 4 ≤ p) (hd : 0 ≤ d) :
    d/2-d/(2*p) ≥ d/4 := by
  have h' : d/(2*p) ≤ d/4 := (div_le_iff₀ (by linarith : 0 < 2*p)).mpr
    (by nlinarith)
  linarith

theorem long_charge {h p : ℝ} (hh : 0 < h) (hp : p ≤ h/100) :
    -h/2 + 4*p ≤ -h/3 ∧ -h/2+3*p < 0 := by
  constructor <;> linarith

theorem holder_balance {q d : ℝ} : d+(1/2-(q+d)) = 1/2-q := by ring
theorem tilt_interpolation {q d : ℝ} (hq : 0 < q) (hd : 0 ≤ d) :
    d/(q+d)*(q+d) = d := by
  exact div_mul_cancel₀ _ (by positivity)

-- Roots and interval margins after the buffer improvement.
theorem limit_equation : 9*((Real.sqrt 13-2)/9)^2+4*((Real.sqrt 13-2)/9)=1 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
theorem reciprocal_equation : ((Real.sqrt 13-2)/9)*(Real.sqrt 13+2)=1 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
theorem physical_equation : (2:ℝ)/(5+Real.sqrt 13) = (5-Real.sqrt 13)/6 := by
  rw [div_eq_iff (by positivity : (5:ℝ)+Real.sqrt 13 ≠ 0)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
theorem physical_improvement : (5-Real.sqrt 13)/6 < (1:ℝ)/4 := by
  have h := Real.sqrt_nonneg (13:ℝ)
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]

theorem delay_condition {a v : ℝ} (ha : 0 < a) :
    (1+3*a)/(7+9*a) < v ↔ 2-2*v-(1-v)/(1+a) < (1+5*v)/2 := by
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 7+9*a)]
  have h : 0 < 1+a := by positivity
  rw [sub_lt_comm, lt_div_iff₀ h]
  constructor <;> intro e <;> nlinarith

theorem junction_condition {a v : ℝ} (ha : 0 < a) :
    (1+2*a)/(6+9*a) < v ↔ 1+(1-v)-(1-3*v)/(1+a) < 8*v := by
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 6+9*a)]
  have h : 0 < 1+a := by positivity
  rw [sub_lt_comm, lt_div_iff₀ h]
  constructor <;> intro e <;> nlinarith

theorem root_criterion {a : ℝ} (ha : 0 < a) :
    max ((1+3*a)/(7+9*a)) ((1+2*a)/(6+9*a)) < a ↔ 1 < 9*a^2+4*a := by
  rw [max_lt_iff, div_lt_iff₀ (by positivity : (0:ℝ) < 7+9*a),
    div_lt_iff₀ (by positivity : (0:ℝ) < 6+9*a)]
  constructor
  · rintro ⟨h, _⟩
    nlinarith
  · intro h
    constructor <;> nlinarith

theorem entry_margin :
    max ((1+3*(262/1000:ℝ))/(7+9*(262/1000))) ((1+2*(262/1000))/(6+9*(262/1000))) < 1/5 := by
  norm_num

theorem temporal_buffer {v d : ℝ} (hd : d < (1+5*v)/2)
    (hv' : v ≤ 1/5) : d < 5*(1+v-d) ∧ d < 1 := by
  constructor <;> linarith

theorem reduced_remainder {v d : ℝ} (hd : d < (1+5*v)/2) :
    2*(d-2*v) < 1+v := by linarith

theorem true_time_error {v : ℝ} (hv : 178/1000 < v) :
    (1-v)/2 - 8*v < -1 := by linarith

theorem remove_charge {x p a c : ℝ} (hx : x ≤ 4*a+c) (hp : p ≤ 0) :
    x+p ≤ 4*a+c := by linarith

theorem triangle_charge {x y z a b : ℝ} (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ x+y) :
    z ≤ a+b := by linarith


-- The continuation after the insertion uses the test conjugated by the swap.
theorem conjugate_jump {E F : Type*} (S J : E → E) (L : E → F)
    (hs : Function.Involutive S) (x : E) :
    L (S (J x)) = L (S (J (S (S x)))) := by rw [hs x]

theorem signed_jump {E : Type*} [AddCommGroup E] (S P : E →+ E)
    (hs : Function.Involutive S) (x : E) :
    S (x-P x) - S (S (S x)-P (S (S x))) = 0 := by rw [hs x, sub_self]

theorem conjugate_generator {E : Type*} [AddCommGroup E] (S A B : E →+ E)
    (hs : Function.Involutive S) (x : E) :
    S (A x + B x) - (A (S x) + S (B (S (S x)))) = S (A x) - A (S x) := by
  rw [hs x, map_add]
  abel

theorem change_continuation {E : Type*} [AddCommGroup E] (a b i j k t : E)
    (h : a+i+j=t) (h' : b+k=t) : i+j-k=b-a := by
  have he : a+i+j = b+k := h.trans h'.symm
  calc
    i+j-k = (a+i+j)-k-a := by abel
    _ = b-a := by rw [he]; abel

theorem tail_length {t d l : ℝ} (ht : 0 ≤ t) (hl : 0 < l)
    (h : 1 ≤ l*d^2) : 2*t/l ≤ 2*(t*d^2) := by
  rw [div_le_iff₀ hl]
  nlinarith [mul_le_mul_of_nonneg_left h ht]

theorem suffix_support {a b p k : ℝ} (h : b ≤ a+k) (h' : a ≤ p) :
    b ≤ p+k := by linarith

end Buffer35
end
