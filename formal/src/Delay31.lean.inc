open scoped BigOperators
noncomputable section
namespace Delay31

theorem entry_exit {R : Type*} [AddCommGroup R] (a b c : R) :
    (a-c)-(b-c) = a-b := by abel

theorem gain_telescope (j g u v w a b c : ℝ) :
    j+(g-j)+(u-a)+(v-b)+(w-c) = (g-a)+(u-b)+(v-c)+w := by ring

theorem phase_restore {R : Type*} [Ring R] (W H F A : R) :
    W*(H*(F*A)) + W*((F*H-H*F)*A) = W*(F*(H*A)) := by noncomm_ring

theorem variance_absorb {g l q v k : ℝ} (hd : 0 ≤ k+1-g) (hq : 0 ≤ q)
    (hv : v ≤ l*(k+1-g)) (h : q*l ≤ 1) : g+q*v ≤ k+1 := by
  nlinarith [mul_le_mul_of_nonneg_left hv hq, mul_le_mul_of_nonneg_right h hd]

theorem frozen_offdiag {a b c l : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a + 2*b*t + c*t^2) (hc : c ≤ l) (hl : 0 < l) :
    b^2 ≤ l*a := by
  have h1 := h (-b/l)
  have h2 := mul_le_mul_of_nonneg_right hc (sq_nonneg (-b/l))
  have h3 : 0 ≤ a + 2*b*(-b/l) + l*(-b/l)^2 := by linarith
  field_simp at h3
  nlinarith

theorem optimize_pair {x y b r : ℝ} (hr : 0 < r)
    (hx : |x| ≤ b) (hy : |y| ≤ b) : |(x-y)/(4*r)| ≤ b/(2*r) := by
  rw [abs_div,abs_of_pos (by positivity : 0 < 4*r)]
  have h : |x-y| ≤ 2*b := by linarith [abs_sub x y]
  calc
    _ ≤ (2*b)/(4*r) := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem half_loss (x : ℝ) (hx : 1/3 < x) : 1/2 < 3*x/(1+3*x) := by
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem sample_power : 3*(17/50:ℝ)/(1+3*(17/50)) < 51/100 := by norm_num

theorem shared_budget (n : ℕ) (d m c : ℕ → ℝ)
    (h : ∀ i < n, m i ≤ d i-d (i+1)+c i) :
    ∑ i ∈ Finset.range n, m i ≤ d 0 - d n + ∑ i ∈ Finset.range n, c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linarith [ih (fun i hi => h i (by omega)),h n (by omega)]

theorem common_child {p q x y a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hm : a ≤ x) (hn : b ≤ y) : p*a + q*b ≤ p*x + q*y :=
  add_le_add (mul_le_mul_of_nonneg_left hm hp) (mul_le_mul_of_nonneg_left hn hq)

theorem triangle_cost {x y z d : ℝ} (h : x+y ≤ d) (k : z ≤ 2*(x+y)) :
    z ≤ 2*d := by linarith

def old (x : ℝ) := 1/3+x
def box (x : ℝ) := 1/3+x/2
def width (x : ℝ) := 2/3+19*x/20
def aux (x : ℝ) := 1/2-4*x/5
def gain (x : ℝ) := 1-aux x
def offset (x : ℝ) := 2+x/10
def mesh (x : ℝ) := 1/4-17*x/20
def tilt (x : ℝ) := offset x+(1+old x)/2+x/10

theorem step {x : ℝ} (hx : 0 < x) :
    box x < 1/3+3*x/4 ∧ 1/3+3*x/4 < old x := by
  unfold box old
  constructor <;> linarith

theorem radius {x : ℝ} (hx : 0 < x) : width x / 2 < box x := by
  unfold width box
  linarith

theorem displacement {x : ℝ} (hx : 0 < x) :
    old x * aux x + width x - box x < gain x := by
  unfold gain aux box width old
  nlinarith [sq_nonneg x]

theorem offset_small {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/15) :
    (9/4)*aux x < 1+old x*aux x := by
  unfold aux old
  nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hu)]

theorem boundary {x : ℝ} (hx : 0 < x) :
    1+(gain x - width x)/2 < 11/12 := by
  unfold gain aux width
  linarith

theorem tilt_room {x : ℝ} (hx : 0 < x) : mesh x*tilt x < width x := by
  unfold mesh tilt width offset old
  nlinarith [sq_nonneg x]

theorem restart {x : ℝ} (hx : 0 < x) :
    11/12-mesh x < width x := by
  unfold mesh width
  linarith

theorem arc_error {x : ℝ} (hx : 0 < x) :
    3*offset x - 2*tilt x < offset x-old x-1 := by
  unfold tilt offset old
  linarith

theorem duration {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/15) :
    0 < mesh x ∧ 1 < offset x-old x := by
  unfold mesh offset old
  constructor <;> linarith

theorem inside {x : ℝ} (hx : 0 < x) :
    2 < 3/2*(4/3+x/4) ∧ 4/3+x/4 < 1+box x := by
  unfold box
  constructor <;> linarith

theorem outer {x : ℝ} (hx : 0 < x) :
    1-(1+box x)/2 < box x := by unfold box; linarith

theorem intermediate {x : ℝ} (hx : 0 < x) :
    93/100 + 79/200 < 1+box x ∧
    93/100+37/100*old x +79/100-(1+box x) < 56/100 := by
  unfold box old
  constructor <;> linarith

theorem layer_cost :
    1+(56/100:ℝ)<2*(79/100:ℝ) ∧ 11/12 < (93/100:ℝ) := by norm_num

end Delay31
end
