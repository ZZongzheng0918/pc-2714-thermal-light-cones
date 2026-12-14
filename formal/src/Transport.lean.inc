open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

variable {β : ℝ} {f : ℝ → ℂ}

theorem heat_deriv (hf : HeatFilter β f) (hh : H.IsHermitian) (ha : A.IsHermitian)
    (u : ℝ) :
    HasDerivAt (fun t : ℝ => heatOp β (H+t • A))
      (average f (H+u • A) A * heatOp β (H+u • A) +
        heatOp β (H+u • A) * average f (H+u • A) A) u := by
  have hu := hh.add (ha.smul (show IsSelfAdjoint u from star_trivial _))
  rw [← bridge_response hf hu A]
  have hd := exp_line ((-(β:ℂ)/2) • H) ((-(β:ℂ)/2) • A) u
  unfold heatOp
  simp_rw [smul_add,smul_comm (-(β:ℂ)/2) _ A]
  exact hd

theorem constant_flow {V : ℝ → SpinMatrix n d}
    (diff : ∀ u ∈ Set.Icc (0:ℝ) 1, HasDerivAt V 0 u) : V 1 = V 0 := by
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s:=Set.Icc (0:ℝ) 1) (f':=fun _ => (0 : SpinMatrix n d))
    (fun u hu => (diff u hu).hasDerivWithinAt)
    (fun _ _ => norm_zero.le) (convex_Icc _ _) (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  simpa [sub_eq_zero] using he

theorem cut_identity (hf : HeatFilter β f) (hh : H.IsHermitian) (ha : A.IsHermitian)
    (S T : ℝ → SpinMatrix n d) (s0 : S 0 = 1) (t0 : T 0 = 1)
    (fw : ∀ u ∈ Set.Icc (0:ℝ) 1, HasDerivAt S (average f (H+u • A) A * S u) u)
    (bw : ∀ u ∈ Set.Icc (0:ℝ) 1, HasDerivAt T (-(T u * average f (H+u • A) A)) u) :
    heatOp β (H+A) = S 1 * heatOp β H * (S 1)ᴴ := by
  have st : S 1 * T 1 = 1 := by
    apply mul_eq_one_comm.mp
    rw [show (1:SpinMatrix n d) = T 0 * S 0 by rw [t0,s0,one_mul]]
    apply constant_flow (V:=fun u => T u * S u)
    intro u hu
    have e := (bw u hu).mul (fw u hu)
    rw [neg_mul,mul_assoc,neg_add_cancel] at e
    exact e
  let V := fun u : ℝ => T u * heatOp β (H+u • A) * star (T u)
  have e : V 1 = V 0 := by
    apply constant_flow
    intro u hu
    have de := ((bw u hu).mul (heat_deriv hf hh ha u)).mul (bw u hu).star
    have herm := hh.add (ha.smul (show IsSelfAdjoint u from star_trivial _))
    simp only [Pi.mul_apply,star_neg,star_mul,avg_herm hf herm ha,neg_mul,mul_add,
      mul_assoc,neg_add_cancel_left,mul_neg,add_neg_cancel] at de
    apply de.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun t => mul_assoc _ _ _
  simp only [V,one_smul,zero_smul,add_zero,t0,conjTranspose_one,one_mul,mul_one,
    star_eq_conjTranspose] at e
  rw [← e,← mul_assoc,← mul_assoc,st,one_mul,mul_assoc,← conjTranspose_mul,st,
    conjTranspose_one,mul_one]

/-- The filter is scalar and universal. There are no finite-system transport
    or normalization assumptions in this existence statement. -/
theorem affine_exists {α J : ℝ} (hj : 0 ≤ J) (P : Bonds α J H)
    (R : Finset (Fin n)) (hf : HeatFilter β f) :
    Nonempty (AffineFlow hj f β P R) := by
  let D := (deleteEdges P hj R).D
  have hd : D.IsHermitian := (deleteEdges P hj R).power.1
  have hh := total_herm P
  have ha := hh.sub hd
  let F := fun u : ℝ => average f (D+u • (H-D)) (H-D)
  have hc : Continuous F := avg_cont hf.int hd ha
  let m := ContinuousLinearMap.mul ℝ (SpinMatrix n d)
  obtain ⟨S,s0,fw⟩ := linear_solution (1:SpinMatrix n d) (m.continuous.comp hc)
  obtain ⟨T,t0,bw⟩ := linear_solution (1:SpinMatrix n d) (m.flip.continuous.comp hc).neg
  refine ⟨⟨S,T,s0,t0,fw,bw,?_⟩⟩
  have key := cut_identity hf hd ha S T s0 t0 fw bw
  rw [add_comm D,sub_add_cancel] at key
  obtain ⟨a,h₁,e₁⟩ := heat_scaled hh β
  obtain ⟨b,h₂,e₂⟩ := heat_scaled hd β
  refine ⟨a/b,div_ne_zero h₁ h₂,?_⟩
  change omega β H = _ • (S 1 * omega β D * (S 1)ᴴ)
  rw [e₁,e₂,key,mul_smul_comm,smul_mul_assoc,smul_smul,div_mul_cancel₀ _ h₂]

end SpinCut
end
