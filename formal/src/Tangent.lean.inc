open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open PC002714 Matrix NormedSpace MeasureTheory
noncomputable section
namespace SpinCut
variable {n d : ℕ} {H A B : SpinMatrix n d}

variable {β : ℝ} {f : ℝ → ℂ}

def br11 (U V : SpinMatrix n d) := U*V - V*U
def sym11 (U V : SpinMatrix n d) := U*V + V*U

theorem heat_commutes11 (β : ℝ) (K : SpinMatrix n d) :
    K * heatOp β K = heatOp β K * K :=
  ((Commute.refl K).smul_right (-(β:ℂ)/2)).exp_right.eq

theorem stationary_derivative11 (hf : HeatFilter β f) (hh : H.IsHermitian)
    (ha : A.IsHermitian) :
    br11 A (heatOp β H) + br11 H (sym11 (average f H A) (heatOp β H)) = 0 := by
  have dk : HasDerivAt (fun t : ℝ => H + t • A) A 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const A).const_add H)
  have dO := heat_deriv hf hh ha 0
  have he : (fun t : ℝ => H + t • A) * (fun t => heatOp β (H + t • A)) =
      (fun t : ℝ => heatOp β (H + t • A)) * (fun t => H + t • A) :=
    funext fun _ => heat_commutes11 β _
  have dl := dk.mul dO
  rw [he] at dl
  have e := dl.unique (dO.mul dk)
  simp only [zero_smul,add_zero] at e
  unfold br11 sym11
  rw [← sub_eq_zero] at e
  convert e using 1
  abel

theorem ising_tangent11 (hf : HeatFilter β f) (hh : H.IsHermitian)
    (ha : A.IsHermitian) :
    br11 A (heatOp β H) + sym11 (br11 H (average f H A)) (heatOp β H) = 0 := by
  have e := stationary_derivative11 hf hh ha
  have h : br11 H (heatOp β H) = 0 := sub_eq_zero.mpr (heat_commutes11 β H)
  calc
    _ = br11 A (heatOp β H) + br11 H (sym11 (average f H A) (heatOp β H)) -
        sym11 (average f H A) (br11 H (heatOp β H)) := by
          unfold br11 sym11
          noncomm_ring
    _ = 0 := by rw [e,h]; simp [sym11]

theorem mixed_commute11 (E D Y : SpinMatrix n d) :
    br11 E (sym11 D Y) = sym11 D (br11 E Y) + sym11 (br11 E D) Y := by
  unfold br11 sym11
  noncomm_ring

theorem ising_defect11 (K W E D Y : SpinMatrix n d) :
    br11 (K+W+E) (Y+sym11 D Y) - (br11 K Y + sym11 D (br11 K Y)) =
    br11 W Y + sym11 (br11 K D) Y + br11 E Y + br11 W (sym11 D Y) +
      sym11 D (br11 E Y) + sym11 (br11 E D) Y := by
  unfold br11 sym11
  noncomm_ring

end SpinCut
end
