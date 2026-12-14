open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

/-- A generator averaged along a cut. The affine interpolation for the
    Gibbs construction is a special case. Neither locality nor probe
    estimates are assumptions in this structure. -/
structure CutPath {α J β K : ℝ} (hj : 0 ≤ J) (f : ℝ → ℂ)
    (P : Bonds α J H) (R : Finset (Fin n))
    (C : GibbsChart β H (deleteEdges P hj R).D K) where
  S : ℝ → SpinMatrix n d
  T : ℝ → SpinMatrix n d
  D : ℝ → SpinMatrix n d
  valid : ∀ u ∈ Set.Icc (0:ℝ) 1, IsPowerLawHamiltonian α J (D u)
  start : S 0 = 1
  start_inv : T 0 = 1
  finish : S 1 = C.S
  finish_inv : T 1 = C.T
  bound : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖S u‖ ≤ K ∧ ‖T u‖ ≤ K
  forward : ∀ u ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt S
    (average f (D u) (H-(deleteEdges P hj R).D) * S u) (Set.Icc 0 1) u
  backward : ∀ u ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt T
    (-(T u * average f (D u) (H-(deleteEdges P hj R).D))) (Set.Icc 0 1) u

variable {α J β K : ℝ} {hj : 0 ≤ J} {f : ℝ → ℂ} {P : Bonds α J H}
  {R : Finset (Fin n)} {C : GibbsChart β H (deleteEdges P hj R).D K}

theorem path_bound (V : CutPath hj f P R C) (A : SpinMatrix n d) {δ : ℝ} (hd : 0 ≤ δ)
    (bound : ∀ u ∈ Set.Icc (0:ℝ) 1,
      ‖A*average f (V.D u) (H-(deleteEdges P hj R).D) -
         average f (V.D u) (H-(deleteEdges P hj R).D)*A‖ ≤ δ) :
    ‖A*C.S-C.S*A‖ ≤ K*(K*δ*K) := by
  let F := fun u => average f (V.D u) (H-(deleteEdges P hj R).D)
  let g := fun u => V.T u * A * V.S u
  let g' := fun u => V.T u * (A*F u-F u*A) * V.S u
  have kp : 0 ≤ K := (norm_nonneg _).trans C.hs
  have der (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      HasDerivWithinAt g (g' u) (Set.Icc 0 1) u := by
    have eq : g' u = -(V.T u * F u)*A*V.S u + V.T u*A*(F u*V.S u) := by
      unfold g'
      noncomm_ring
    rw [eq]
    exact ((V.backward u hu).mul_const A).mul (V.forward u hu)
  have gd (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : ‖g' u‖ ≤ K*δ*K := by
    have bs := V.bound u hu
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul bs.2 (bound u hu) (norm_nonneg _) kp))
      bs.1 (norm_nonneg _) (by positivity))
  have step := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le der gd (convex_Icc _ _)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [g,V.start_inv,V.start,V.finish_inv,V.finish,one_mul,mul_one,sub_zero,
    Real.norm_eq_abs,abs_one] at step
  have eq : A*C.S-C.S*A = C.S*(C.T*A*C.S-A) := by
    rw [mul_sub,← mul_assoc,← mul_assoc,C.st,one_mul]
  rw [eq]
  exact (norm_mul_le _ _).trans (mul_le_mul C.hs step (norm_nonneg _) kp)

theorem path_locality (α J K : ℝ) (f : ℝ → ℂ) (hf : Integrable f)
    (ha : 2 < α) (hj : 0 ≤ J) (hk : 1 ≤ K) (ζ : ℝ) (hz : 0 < ζ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (n d : ℕ) (H A : SpinMatrix n d) (P : Bonds α J H)
      (R : Finset (Fin n)) (x : Fin n) (β : ℝ)
      (C : GibbsChart β H (deleteEdges P hj R).D K),
      Nonempty (CutPath hj f P R C) → (∃ b : ℕ, Straight R b) → Remote R x r →
      IsUnitObservable x A → ‖A*C.S-C.S*A‖ ≤ ζ := by
  have kp : 0 < K := by linarith
  let δ := ζ/(K*K*K)
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨r,rp,near⟩ := averaged_locality α J f hf ha hj δ dp
  refine ⟨r,rp,?_⟩
  rintro n d H A P R x β C ⟨V⟩ st remote unit
  apply (path_bound V A dp.le (fun u hu => near n d H (V.D u) A P R x st remote
    (V.valid u hu) unit)).trans
  exact le_of_eq (by unfold δ; field_simp)

end SpinCut
end
