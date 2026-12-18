open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
/-- A frequency grid starts at zero. Cell i ends at x (i+1). -/
def gridOrdered (x : ℕ → ℝ) (N : ℕ) : Prop :=
  x 0 = 0 ∧ ∀ i < N, 0 ≤ x i ∧ x i ≤ x (i+1)

def freqTail (a : ℕ → ℝ) (N i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico i N, a j

theorem freqTail_last (a : ℕ → ℝ) (N : ℕ) : freqTail a N N = 0 := by
  simp [freqTail]

theorem freqTail_step (a : ℕ → ℝ) {N i : ℕ} (hi : i < N) :
    freqTail a N i = a i + freqTail a N (i+1) := by
  unfold freqTail
  have he : Finset.Ico i N = insert i (Finset.Ico (i+1) N) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [he, Finset.sum_insert (by simp)]

theorem freq_parts (a f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, a i * (f (i+1) - f 0) =
      ∑ i ∈ Finset.range N, freqTail a N i * (f (i+1) - f i) := by
  let p := fun i => freqTail a N i * (f i - f 0)
  have h : ∑ i ∈ Finset.range N, (p i - p (i+1)) = 0 := by
    rw [Finset.sum_range_sub']
    simp [p, freqTail_last]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [p]
  rw [freqTail_step a (Finset.mem_range.mp hi)]
  ring

def freqSignal (a x : ℕ → ℝ) (N : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range N, a i * (Real.cos (x (i+1)*t) - 1)

def freqCost (a x : ℕ → ℝ) (N : ℕ) :=
  pairCost (freqTail a N) (fun i => x (i+1)) x N

theorem freq_signal_pairs (a x : ℕ → ℝ) {N : ℕ} (hx : gridOrdered x N) (t : ℝ) :
    freqSignal a x N t =
      pairedSignal (freqTail a N) 0 (fun i => x (i+1)) x 0 N t := by
  simpa [freqSignal, pairedSignal, hx.1] using
    freq_parts a (fun i => Real.cos (x i*t)) N

theorem freq_bound (a x : ℕ → ℝ) {N : ℕ} (hx : gridOrdered x N) (t : ℝ) :
    freqSignal a x N t ≤ freqCost a x N * |t| := by
  rw [freq_signal_pairs a x hx t]
  exact paired_bound _ _ _ _ _ _ _ (fun _ _ => le_rfl)

theorem freq_dual_le (a x f : ℕ → ℝ) {N : ℕ}
    (h : ∀ i < N, |f (i+1) - f i| ≤ |x (i+1) - x i|) :
    ∑ i ∈ Finset.range N, a i * (f (i+1) - f 0) ≤ freqCost a x N := by
  rw [freq_parts]
  apply Finset.sum_le_sum
  intro i hi
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i (Finset.mem_range.mp hi)) (abs_nonneg _)

theorem freq_dual_witness (a x : ℕ → ℝ) (N : ℕ) :
    ∃ f : ℕ → ℝ, (∀ i < N, |f (i+1) - f i| ≤ |x (i+1) - x i|) ∧
      ∑ i ∈ Finset.range N, a i * (f (i+1) - f 0) = freqCost a x N := by
  let d := fun i => if 0 ≤ freqTail a N i then |x (i+1) - x i| else -|x (i+1) - x i|
  let f := fun k => ∑ i ∈ Finset.range k, d i
  have step (i : ℕ) : f (i+1) - f i = d i := by simp [f, Finset.sum_range_succ]
  refine ⟨f, fun i _ => ?_, ?_⟩
  · rw [step]
    dsimp [d]
    split <;> simp
  · rw [freq_parts]
    apply Finset.sum_congr rfl
    intro i _
    rw [step]
    dsimp [d]
    split
    · rename_i h
      rw [abs_of_nonneg h]
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h)]
      ring

/-- The second tail carries one extra power of frequency. -/
def torqueTail (a x : ℕ → ℝ) (N : ℕ) := freqTail (fun i => x (i+1)*a i) N

def tailPrimitive (a x : ℕ → ℝ) (N i : ℕ) :=
  torqueTail a x N i - x i * freqTail a N i

def tailSquare (x S : ℕ → ℝ) (N : ℕ) :=
  ∑ i ∈ Finset.range N, (x (i+1)-x i)*(S i)^2

theorem tail_primitive_step (a x : ℕ → ℝ) {N i : ℕ} (hi : i < N) :
    tailPrimitive a x N i =
      tailPrimitive a x N (i+1) + (x (i+1)-x i) * freqTail a N i := by
  unfold tailPrimitive torqueTail
  rw [freqTail_step _ hi, freqTail_step a hi]
  ring

theorem tail_square_identity (u v s b p q : ℝ) (hp : p = q+(v-u)*s) (hb : b = p+u*s) :
    (v-u)*b^2 - (u*p^2-v*q^2) =
      (v-u)*((u^2+u*v+v^2)/3*s^2 + 2/3*(p^2+p*q+q^2)) := by
  subst b p
  ring

theorem tail_cell_young (u v s R : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) (hr : 0 < R) :
    (v-u)*|s| ≤ (R^2/(R+u)-R^2/(R+v)) +
      (v-u)*s^2 + (v-u)*((u^2+u*v+v^2)/3*s^2)/R^2 := by
  have hv0 := hu.trans hv
  have hw : 0 < (R+u)*(R+v) := by positivity
  have h : |s| ≤ R^2/((R+u)*(R+v)) + (R+u)*(R+v)*s^2/(4*R^2) := by
    field_simp
    nlinarith only [sq_nonneg (2*R^2-(R+u)*(R+v)*|s|),
      show ((R+u)*(R+v))^2*|s|^2 = ((R+u)*(R+v))^2*s^2 by rw [sq_abs]]
  have h2 : (R+u)*(R+v)*s^2/(4*R^2) ≤ s^2 + (u^2+u*v+v^2)/3*s^2/R^2 := by
    have z : (R+u)*(R+v) ≤ 4 * (R^2 + (u^2+u*v+v^2)/3) := by
      nlinarith [sq_nonneg (R-u),sq_nonneg (R-v),mul_nonneg hu hv0]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right z (sq_nonneg s)]
  have z := mul_le_mul_of_nonneg_left (h.trans (add_le_add_right h2 _)) (sub_nonneg.mpr hv)
  apply z.trans
  apply le_of_eq
  field_simp
  ring

end SpinCut
end
