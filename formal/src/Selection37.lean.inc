noncomputable section
namespace Selection37

-- Quantitative estimates on the two outcomes of a Hilbert projection.
theorem split_gap (s t a b : ℝ) (hl : s^2 + t^2 = 1) (hr : a^2 + b^2 = 1) :
    s*a+t*b = 1-((s-a)^2+(t-b)^2)/2 := by
  nlinarith

theorem split_linear {x y a b h s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : x ≤ a+h*b+h^2) (hy : y ≤ b+h*a+h^2) :
    s*x+t*y ≤ s*a+t*b+h*(s*b+t*a)+(s+t)*h^2 := by
  nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]

theorem cross_bound (s t a b h : ℝ) (hl : s^2+t^2 = 1) :
    h*(s*b+t*a) ≤ 2*h*s*t + ((s-a)^2+(t-b)^2)/4 + h^2 := by
  nlinarith [sq_nonneg ((b-t)/2-h*s), sq_nonneg ((a-s)/2-h*t),
    congrArg (fun z : ℝ => h^2*z) hl]

theorem mass_bound (s t h : ℝ) (hl : s^2+t^2 = 1) :
    (s+t)*h^2 ≤ 2*h^2 := by
  have hst : s+t ≤ 2 := by nlinarith [sq_nonneg (s-1),sq_nonneg (t-1)]
  nlinarith [mul_le_mul_of_nonneg_right hst (sq_nonneg h)]

theorem local_law {x y a b h s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hl : s^2+t^2 = 1) (hr : a^2+b^2 = 1)
    (hx : x ≤ a+h*b+h^2) (hy : y ≤ b+h*a+h^2) :
    s*x+t*y-1 + ((s-a)^2+(t-b)^2)/4 ≤ 2*h*s*t + 3*h^2 := by
  linarith [split_linear hs ht hx hy, split_gap s t a b hl hr,
    cross_bound s t a b h hl, mass_bound s t h hl]

theorem one_child {x a b h : ℝ} (hr : a^2+b^2 = 1)
    (hx : x ≤ a+h*b+h^2) :
    x-1+((1-a)^2+b^2)/4 ≤ 3*h^2 := by
  have hc := local_law (x:=x) (y:=b+h*a+h^2) (s:=1) (t:=0)
    (by norm_num) (by norm_num) (by norm_num) hr hx (le_refl _)
  linarith

theorem weighted_step {c u v g₁ g₂ m₁ m₂ r s t h : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hc : c ≤ 2*h*r + 3*h^2)
    (hu : u ≤ 2*h*g₁ + 3*h^2*m₁)
    (hv : v ≤ 2*h*g₂ + 3*h^2*m₂) :
    c+s*u+t*v ≤ 2*h*(r+s*g₁+t*g₂)+3*h^2*(1+s*m₁+t*m₂) := by
  nlinarith [mul_le_mul_of_nonneg_left hu hs,mul_le_mul_of_nonneg_left hv ht]

theorem balance (s t : ℝ) (hl : s^2+t^2=1) : 2*s*t ≤ 1 := by
  nlinarith [sq_nonneg (s-t)]

theorem local_tilt {u h p b a : ℝ} (hk : u ≤ a + h*b + h^2)
    (hp : h = p) (hn : a^2+b^2=1) : u ≤ 1+3*p^2 := by
  subst p
  nlinarith [one_child hn hk, sq_nonneg (1-a), sq_nonneg b]

theorem removal_charge {x y r u : ℝ} (h : x+y ≤ r) (hu : u ≤ x) :
    u+y ≤ r := by linarith

theorem path_total {f g : ℕ → ℝ} (h : ∀ k, f (k+1) ≤ f k + (g (k+1) - g k))
    (n : ℕ) : f n - f 0 ≤ g n - g 0 := by
  induction n with
  | zero => linarith
  | succ k ih => linarith [h k]

theorem dual_clarkson {a b c : ℝ} (h : a+b ≤ 2+2*c) (hb : 1 ≤ b) :
    a ≤ 1+2*c := by linarith

theorem signed_loss {b a u e : ℝ} (h : u ≤ b+e-a) (hb : b ≤ 1)
    (ha : 0 ≤ a) : u ≤ 1+e := by linarith

theorem squared_loss {u a b c : ℝ} (h : u ≤ a*b-c*b^2)
    (hc : 0 < c) : 4*c*u ≤ a^2 := by
  nlinarith [mul_le_mul_of_nonneg_left h hc.le, sq_nonneg (a-2*c*b)]

theorem bridge_bound {x s n h l k : ℝ}
    (h₁ : k*x ≤ k*s+h+l) (h₂ : h ≤ k^2*n) :
    k*(x-s) ≤ k^2*n+l := by linarith

theorem balance_bulk {x s n l k : ℝ} (hk : 0 < k)
    (h : k*(x-s) ≤ k^2*n+l) (hkl : k^2*n = l) :
    x ≤ s + 2*k*n := by
  apply le_of_mul_le_mul_left _ hk
  nlinarith

theorem balance_cap {x s n l k : ℝ} (hk : 0 < k)
    (h : k*(x-s) ≤ k^2*n+l) (hkl : k^2*n ≤ l) :
    x ≤ s + 2*l/k := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hk]
  linarith

theorem rare_bulk {d n k e : ℝ} (hk : 2*k*n = d)
    (h : e ≤ -k*d+k^2*n) (hn : 0 ≤ n) : 4*n*e ≤ -d^2 := by
  rw [← hk] at h ⊢
  nlinarith [mul_le_mul_of_nonneg_left h hn]

theorem rare_cap {d n k e : ℝ} (hk : 2*k*n ≤ d)
    (h : e ≤ -k*d+k^2*n) (hpos : 0 ≤ k) : 2*e ≤ -k*d := by
  nlinarith [mul_le_mul_of_nonneg_left hk hpos]

theorem rare_depth {d n l : ℝ} (h : d^2 ≤ n*l) (hl : 0 < l) :
    d^2/l ≤ n := (div_le_iff₀ hl).mpr h

theorem root_tail {a n r c : ℝ} (ha : a ≤ n*r)
    (hn : n ≤ c) (hr : 0 ≤ r) : a ≤ c*r := ha.trans (mul_le_mul_of_nonneg_right hn hr)

theorem witness_step {s a e b n : ℝ} (h : a ≤ s+e*b) (hs : s ≤ n*b) :
    a ≤ (n+e)*b := by nlinarith

theorem small_defect {a b c : ℝ} (h : a ≤ b+c) (hc : 2*c ≤ a) :
    a/2 ≤ b := by linarith

theorem aligned_power {d a b : ℝ} (hd : 0 < d)
    (ha : 0 ≤ a) (h : a ≤ b*d) : (a/d)^2 ≤ b^2 := by
  have h₁ := (div_le_iff₀ hd).mpr h
  have h₂ := div_nonneg ha hd.le
  nlinarith

theorem history_squares {n : ℕ} {a e : ℕ → ℝ}
    (h : ∀ j, a (j+1)^2 ≤ a j^2 + e j^2) (hz : a 0 = 0) :
    a n^2 ≤ ∑ j ∈ Finset.range n, e j^2 := by
  induction n with
  | zero => simp [hz]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (h k).trans (add_le_add ih (le_refl _))

theorem small_step {a b : ℝ} (h : a^2+b^2 = 1) :
    1-a ≤ (1-a)^2+b^2 := by nlinarith [sq_nonneg (1-a),sq_nonneg b]

theorem likelihood_partition {a k b : ℝ} (h : a ≤ k+b) : a-k ≤ b := by linarith

theorem ladder_cost {L m a c : ℝ} (ha : 0 < a) (hm : m = L*a) :
    m*(c*L/a) = c*L^2 := by
  rw [hm]
  field_simp

theorem log_charge {t a s x : ℝ} (h : t ≤ x-1) (ha : s*a = x*s^2) :
    s^2*t ≤ s*a-s^2 := by
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg s)]

end Selection37
end
