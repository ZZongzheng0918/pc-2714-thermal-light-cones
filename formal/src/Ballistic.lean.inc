/- Uniform propagation from a one-step estimate. No assumptions about the
   inclusion of the intermediate ranges. -/
open Filter Topology
noncomputable section
namespace ThermalCut

/-- The growth rate of the dyadic profile fits strictly below the growth
    rate of the time intervals precisely when the decay power exceeds one. -/
theorem chooseScales (s C : ℝ) (hs : 1 < s) (hc : 0 ≤ C) :
    ∃ w θ η M a : ℝ, 1 ≤ w ∧ w < 2 ∧ 0 < θ ∧ θ < 1/2 ∧ 0 < η ∧
      C ≤ M ∧ 0 < a ∧
      (1/(1-2*θ))^s * C ≤ η * M ∧
      ((1/θ)^s)^2 * (M * (1/a)^s) ≤ η ∧
      2*(1/(1-θ))^s + 2*η ≤ w^s := by
  have h2 : (2:ℝ) < (2:ℝ)^s := Real.self_lt_rpow_of_one_lt (by norm_num) hs
  have ht : Tendsto (fun z : ℝ => z ^ s) (𝓝[<] (2:ℝ)) (𝓝 ((2:ℝ)^s)) :=
    (show ContinuousAt (fun z : ℝ => z ^ s) 2 by fun_prop (disch := norm_num)).continuousWithinAt
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := ((ht.eventually (eventually_gt_nhds h2)).and
    (((show Tendsto (fun z : ℝ => z) (𝓝[<] (2:ℝ)) (𝓝 2) from
        tendsto_id.mono_left nhdsWithin_le_nhds).eventually
          (eventually_gt_nhds (by norm_num : (1:ℝ) < 2))).and
            (show ∀ᶠ z in 𝓝[<] (2:ℝ), z < 2 from self_mem_nhdsWithin))).exists
  change 2 < w ^ s at hw₁
  change 1 < w at hw₂
  let η := (w^s - 2)/8
  have he : 0 < η := by dsimp [η]; linarith
  have hsl : 2*(1/(1-(0:ℝ)))^s + 2*η < w^s := by simp only [sub_zero, div_one, Real.one_rpow, mul_one]; dsimp [η]; linarith
  have hct : Tendsto (fun z : ℝ => 2*(1/(1-z))^s + 2*η)
      (𝓝[>] (0:ℝ)) (𝓝 (2*(1/(1-(0:ℝ)))^s + 2*η)) :=
    (show ContinuousAt (fun z : ℝ => 2*(1/(1-z))^s + 2*η) 0 by
       fun_prop (disch := norm_num)).continuousWithinAt
  obtain ⟨θ, hb, hθ, hθ'⟩ := ((hct.eventually (eventually_lt_nhds hsl)).and
    ((show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin).and
      ((show Tendsto (fun z : ℝ => z) (𝓝[>] (0:ℝ)) (𝓝 0) from
          tendsto_id.mono_left nhdsWithin_le_nhds).eventually
            (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2))))).exists
  change θ < 1/2 at hθ'
  have hden : 0 < 1-2*θ := by linarith
  let M := max C ((1/(1-2*θ))^s * C / η)
  have hM : C ≤ M := le_max_left _ _
  have hM0 := hc.trans hM
  let K := ((1/θ)^s)^2 * M
  let a := max 1 (K / η)
  have ha : 1 ≤ a := le_max_left _ _
  have ha0 : 0 < a := by linarith
  refine ⟨w,θ,η,M,a,hw₂.le,hw₃,hθ,hθ',he,hM,ha0,?_,?_,hb.le⟩
  · rw [mul_comm η]
    exact (div_le_iff₀ he).mp (le_max_right _ _)
  · rw [← mul_assoc]
    have hk : K / η ≤ a := le_max_right _ _
    have hk0 : 0 ≤ K := by unfold K; positivity
    have hu : (1:ℝ)/a ≤ 1 := (div_le_iff₀ ha0).mpr (by linarith)
    calc
      _ ≤ K * (1/a) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_le_one (by positivity) hu hs.le) hk0
      _ = K / a := by ring
      _ ≤ η := (div_le_iff₀ ha0).mpr (by linarith [(div_le_iff₀ he).mp hk])

/-- The linear window only needs small fixed error. We retain an explicit
    rate in the ratio of the dyadic time to the separation. -/
theorem fixedDyadic (C s ε : ℝ) (hc : 0 ≤ C) (hs : 1 < s) (he : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (e : ℕ → ℝ → ℝ),
    (∀ j d, 0 ≤ e j d) →
    (∀ d, 0 < d → e 0 d ≤ C * (1/d)^s) →
    (∀ j d q, 0 < q → 2*q < d →
      e (j+1) d ≤ 2 * e j (d-q) + (e j q)^2 + C * (1/(d-2*q))^s) →
    ∀ j d, L*(2:ℝ)^j ≤ d → e j d ≤ ε := by
  obtain ⟨w,θ,η,M,a,hw,hw2,hθ,hθ2,hη,hM,ha,hmη,haη,hwη⟩ := chooseScales s C hs hc
  have hm := hc.trans hM
  have hw0 : 0 < w := by linarith
  let L := max 2 (max (2*a/(2-w)) (2*M/ε))
  have hL : 2 ≤ L := le_max_left _ _
  have hLa : 2*a ≤ L*(2-w) :=
    (div_le_iff₀ (by linarith : 0 < 2-w)).mp
      ((le_max_left _ _).trans (le_max_right _ _))
  have hLM : 2*M ≤ L*ε :=
    (div_le_iff₀ he).mp ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨L,by linarith,?_⟩
  intro e hn hinit hrec j d hd
  let R : ℕ → ℝ := fun i => Nat.rec 0 (fun k r => 2*r + a*w^k) i
  have r0 : R 0 = 0 := rfl
  have rr (i : ℕ) : R (i+1) = 2*R i + a*w^i := rfl
  have bound := power_transfer e R M C w s θ a η hc hM hw (by linarith)
    hθ hθ2 ha hη.le hmη haη hwη hn r0 rr hinit hrec
  have hid := radius_identity R a w r0 rr j
  have hj : 0 < (2:ℝ)^j := by positivity
  have hwj : w^j ≤ (2:ℝ)^j := pow_le_pow_left₀ hw0.le hw2.le j
  have half : 2*R j ≤ d := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 2-w)
    have lhs := mul_le_mul_of_nonneg_right hLa hj.le
    have rhs := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 2-w)
    linarith [show 0 ≤ a*w^j by positivity]
  have hbig : 2*(2:ℝ)^j ≤ d := (mul_le_mul_of_nonneg_right hL hj.le).trans hd
  have hg : 0 < d - R j := by linarith
  have hu : w^j / (d-R j) ≤ 1 := (div_le_iff₀ hg).mpr (by linarith)
  apply (bound j d (by linarith)).trans
  unfold profile
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one (by positivity) hu hs.le) hm).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hg]
  have h1 := mul_le_mul_of_nonneg_right hLM hj.le
  have h2 := mul_le_mul_of_nonneg_right hd he.le
  linarith [mul_le_mul_of_nonneg_left hwj hm, mul_le_mul_of_nonneg_left half he.le]

theorem timeIndex (u : ℝ) (hu : 0 ≤ u) :
    ∃ j : ℕ, u ≤ (2:ℝ)^j ∧ (2:ℝ)^j ≤ 1+2*u := by
  classical
  have hex : ∃ j : ℕ, u ≤ (2:ℝ)^j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt u (by norm_num : (1:ℝ) < 2)
    exact ⟨j,hj.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases h : Nat.find hex with
  | zero => simp; linarith
  | succ j =>
    have hj : ¬u ≤ (2:ℝ)^j := Nat.find_min hex (by omega : j < Nat.find hex)
    rw [pow_succ]
    linarith

section CutOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Op" => E →L[ℂ] E

/-- Local hypotheses for a single system. C and s are shared by the family.
The only dynamical estimate required here is for times of magnitude at most one. -/
structure Cuts (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (C s : ℝ) where
  P : ℝ → (E →L[ℂ] E)
  U : ℝ → (E →L[ℂ] E)
  pn : ∀ b, ‖P b‖ ≤ 1
  qn : ∀ b, ‖1 - P b‖ ≤ 1
  un : ∀ t, ‖U t‖ ≤ 1
  zero : U 0 = 1
  half : ∀ t, U t = U (t/2) * U (t/2)
  step : ∀ a b t : ℝ, a < b → |t| ≤ 1 →
    ‖(1-P b) * U t * P a‖ ≤ C * (1/(b-a))^s

namespace Cuts
variable {C s : ℝ} (X : Cuts E C s)

def transferSet (j : ℕ) (d : ℝ) : Set ℝ :=
  {z | ∃ a b t : ℝ, d ≤ b-a ∧ |t| ≤ (2:ℝ)^j ∧ z = ‖(1-X.P b)*X.U t*X.P a‖}

def peak (j : ℕ) (d : ℝ) : ℝ := sSup (X.transferSet j d)

theorem at_gap {j : ℕ} {d a b t : ℝ} (hd : d ≤ b-a) (ht : |t| ≤ (2:ℝ)^j) :
    ‖(1-X.P b)*X.U t*X.P a‖ ≤ X.peak j d := by
  have bdd : BddAbove (X.transferSet j d) := by
    refine ⟨1, ?_⟩
    rintro z ⟨u,v,w,_,_,rfl⟩
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (X.pn _)).trans
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (X.un _)).trans
        (X.qn _))))
  exact le_csSup bdd ⟨a,b,t,hd,ht,rfl⟩

theorem peak_nonneg (j : ℕ) (d : ℝ) : 0 ≤ X.peak j d :=
  (norm_nonneg _).trans (X.at_gap (a:=0) (b:=d) (t:=0) (by simp)
    (by rw [abs_zero]; positivity))

theorem peak_le (j : ℕ) (d v : ℝ)
    (bnd : ∀ a b t : ℝ, d ≤ b-a → |t| ≤ (2:ℝ)^j →
      ‖(1-X.P b)*X.U t*X.P a‖ ≤ v) : X.peak j d ≤ v := by
  apply csSup_le
  · exact ⟨_,0,d,0,by simp,by rw [abs_zero]; positivity,rfl⟩
  · rintro z ⟨a,b,t,hd,ht,rfl⟩
    exact bnd a b t hd ht

theorem small (hc : 0 ≤ C) (hs : 0 ≤ s)
    {a b t d : ℝ} (hd : 0 < d) (hgap : d ≤ b-a) (ht : |t| ≤ 1) :
    ‖(1-X.P b)*X.U t*X.P a‖ ≤ C * (1/d)^s := by
  refine (X.step a b t (by linarith) ht).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ hs) hc)
  · exact div_nonneg zero_le_one (hd.le.trans hgap)
  · exact div_le_div_of_nonneg_left zero_le_one hd hgap

/-- Construct the full recurrence from actual operator maps, including
    the error for two imperfectly nested cuts at time zero. -/
theorem recurrence (hc : 0 ≤ C) (hs : 0 ≤ s) (j : ℕ) (d q : ℝ)
    (_hq : 0 < q) (hd : 2*q < d) :
    X.peak (j+1) d ≤ 2*X.peak j (d-q) + (X.peak j q)^2 + C*(1/(d-2*q))^s := by
  apply X.peak_le
  intro a b t hab ht
  have th : |t/2| ≤ (2:ℝ)^j := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa [pow_succ] using ht)
  have one := X.at_gap (d:=d-q) (a:=a+q) (b:=b) (by linarith) th
  have two := X.at_gap (d:=d-q) (a:=a) (b:=b-q) (by linarith) th
  have thr := X.at_gap (d:=q) (a:=b-q) (b:=b) (by linarith) th
  have four := X.at_gap (d:=q) (a:=a) (b:=a+q) (by linarith) th
  have gap := X.small hc hs (a:=a+q) (b:=b-q) (t:=0) (d:=d-2*q)
    (by linarith) (by linarith) (by simp)
  rw [X.zero, mul_one] at gap
  have hspl := split (X.P a) (1-X.P b) (X.U (t/2)) (X.U (t/2))
    (X.P (a+q)) (X.P (b-q)) (X.pn _) (X.qn _) (X.un _) (X.un _)
  rw [X.half t, ← mul_assoc (1-X.P b)]
  refine hspl.trans ?_
  rw [two_mul, pow_two]
  exact add_le_add (add_le_add (add_le_add one two)
      (mul_le_mul thr four (norm_nonneg _) (X.peak_nonneg _ _))) gap

end Cuts
end CutOperators
/-- Uniform in the dimension of the state space and in the whole family of
    maps. No prefactor deteriorating with the size of the chain occurs. -/
theorem ballistic (C s ε : ℝ) (hc : 0 ≤ C) (hs : 1 < s) (he : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
        (X : Cuts E C s) (a b t : ℝ), L*(1+2*|t|) ≤ b-a →
        ‖(1-X.P b)*X.U t*X.P a‖ ≤ ε := by
  obtain ⟨L,hL,run⟩ := fixedDyadic C s ε hc hs he
  refine ⟨L,hL,?_⟩
  intro E _ _ X a b t h
  obtain ⟨j,hj,hu⟩ := timeIndex _ (abs_nonneg t)
  have hs' : 0 ≤ s := by linarith
  have first : ∀ d, 0 < d → X.peak 0 d ≤ C*(1/d)^s := by
    intro d hd
    apply X.peak_le
    intro u v t hg ht
    exact X.small hc hs' hd hg (by simpa using ht)
  apply (X.at_gap (le_refl (b-a)) hj).trans
  exact run X.peak X.peak_nonneg first (X.recurrence hc hs') j (b-a)
    ((mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ L)).trans h)

end ThermalCut
end
