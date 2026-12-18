open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}
/-- Values of the sliding window on the frequency grid, with e the zero-time signal. -/
def windowNode (a x : ℕ → ℝ) (N : ℕ) (e : ℝ) (i : ℕ) :=
  e*x i - tailPrimitive a x N 0 + tailPrimitive a x N i

def nodeTV (Y : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range k, |Y (i+1)-Y i|

theorem nodeTV_end (Y : ℕ → ℝ) {i k : ℕ} (hi : i ≤ k) :
    |Y i-Y 0| ≤ nodeTV Y k := by
  unfold nodeTV
  rw [← Finset.sum_range_sub Y i]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hi) (by intros; exact abs_nonneg _))

theorem node_step (a x : ℕ → ℝ) (e : ℝ) {N i : ℕ} (hi : i < N) :
    windowNode a x N e (i+1) - windowNode a x N e i =
      (e - freqTail a N i) * (x (i+1)-x i) := by
  unfold windowNode
  linarith only [tail_primitive_step a x hi]

theorem node_variation (a x : ℕ → ℝ) (e b : ℝ) {N k : ℕ} (hk : k ≤ N) :
    nodeTV (fun i => windowNode a x N e i - b*x i) k =
      gridVariation (freqTail a N) x k (e-b) := by
  unfold nodeTV gridVariation
  apply Finset.sum_congr rfl
  intro i hi
  have h := node_step a x e ((Finset.mem_range.mp hi).trans_le hk)
  rw [← abs_mul]
  apply abs_eq_abs.mpr
  right
  linarith

theorem node_chord_bound (Y x : ℕ → ℝ) {k : ℕ} (hx : gridOrdered x k)
    (hz : Y 0 = 0) (c b : ℝ) (h : Y k = b*x k) :
    nodeTV (fun i => Y i - b*x i) k ≤ 2*nodeTV (fun i => Y i - c*x i) k := by
  let T := fun i => Y i-c*x i
  have z : |c-b| * x k ≤ nodeTV T k := by
    have hn : 0 ≤ x k := by
      cases k with
      | zero => exact le_of_eq hx.1.symm
      | succ j => exact (hx.2 j (by omega)).1.trans (hx.2 j (by omega)).2
    have d : T k - T 0 = -((c-b)*x k) := by
      simp only [T,h,hz,hx.1]
      ring
    have u := nodeTV_end T (i:=k) le_rfl
    rwa [d, abs_neg,abs_mul, abs_of_nonneg hn] at u
  have sub : nodeTV (fun i => Y i - b*x i) k ≤ nodeTV T k + |c-b| * x k := by
    have htel : ∑ i ∈ Finset.range k, (x (i+1)-x i) = x k := by
      rw [Finset.sum_range_sub, hx.1,sub_zero]
    unfold nodeTV
    rw [← htel, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [show Y (i+1) - b*x (i+1) - (Y i-b*x i) =
      (T (i+1)-T i)+(c-b)*(x (i+1)-x i) by dsimp [T];ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hx.2 i (Finset.mem_range.mp hi)).2)]
  exact sub.trans (by change nodeTV T k + _ ≤ 2 * nodeTV T k; linarith)

theorem window_lower (a x w : ℕ → ℝ) (e b : ℝ) {N k : ℕ} (hk : k ≤ N)
    (hx : gridOrdered x k) (hw : ∀ i < k, w (i+1) = 1)
    (h : windowNode a x N e k = b*x k) :
    nodeTV (fun i => windowNode a x N e i - b*x i) k ≤
      2*freqCost (fun j => a j*w (j+1)) x N := by
  let A := fun j => a j*w (j+1)
  let c := e + (freqTail A N k - freqTail a N k)
  have hz : windowNode a x N e 0 = 0 := by simp [windowNode,hx.1]
  apply (node_chord_bound _ x hx hz c b h).trans
  rw [node_variation a x e c hk]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold gridVariation freqCost pairCost
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hk) (by intros; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  apply Finset.sum_le_sum
  intro i hi
  have t : freqTail a N i - (e-c) = freqTail A N i := by
    have v := freq_flat_prefix a w hk hw i (Finset.mem_range.mp hi).le
    dsimp [c,A]
    linarith
  rw [t]

theorem window_upper (a x w : ℕ → ℝ) (e b : ℝ) {N : ℕ} (hx : gridOrdered x N)
    {R L : ℝ} (hr : 0 < R) (hl : 0 ≤ L)
    (hR : ∀ i < N, x i ≤ R) (hn : w N = 0)
    (hw : ∀ i < N, |w (i+1)| ≤ 1)
    (hd : ∀ i < N, |w (i+1)-w i| ≤ L/R*|x (i+1)-x i|) :
    freqCost (fun i => a i*w (i+1)) x N ≤
      (1+L)*nodeTV (fun i => windowNode a x N e i - b*x i) N := by
  rw [node_variation a x e b (le_refl N)]
  exact freq_detrend a x w hx hr hl hR hn hw hd _

theorem nodal_unpin (Y x : ℕ → ℝ) {k : ℕ} (hx : gridOrdered x k)
    (b : ℝ) (h : Y k = b*x k) :
    nodeTV Y k ≤ nodeTV (fun i => Y i - b*x i) k + |Y k| := by
  have hn : 0 ≤ x k := by
    cases k with
    | zero => exact le_of_eq hx.1.symm
    | succ j => exact (hx.2 j (by omega)).1.trans (hx.2 j (by omega)).2
  have htel : ∑ i ∈ Finset.range k, (x (i+1)-x i) = x k := by
    rw [Finset.sum_range_sub, hx.1,sub_zero]
  unfold nodeTV
  rw [h,abs_mul,abs_of_nonneg hn,← htel,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have z := abs_add_le (Y (i+1) - b*x (i+1) - (Y i - b*x i)) (b*(x (i+1)-x i))
  rw [show Y (i+1)-b*x (i+1)-(Y i-b*x i)+b*(x (i+1)-x i) = Y (i+1)-Y i by ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr (hx.2 i (Finset.mem_range.mp hi)).2)] at z
  exact z

end SpinCut
end
