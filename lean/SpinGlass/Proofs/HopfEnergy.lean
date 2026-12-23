-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfXiGrad
public import SpinGlass.Proofs.HopfCone

/-! The integrated Hamiltonian on bounded paths. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

variable {ξ : Mat k → ℝ}

theorem xi_path_meas (h : XiGood ξ) {p : Path k} (hp : L2P p) :
    AEStronglyMeasurable (fun s => ξ (p s)) (volume.restrict unitTime) := by
  have hm : AEMeasurable (fun s => Matrix.of.symm (p s)) (volume.restrict unitTime) :=
    aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j =>
      (hp i j).aestronglyMeasurable.aemeasurable
  exact h.smooth.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable

/-- On a ball `ξ` is bounded. -/
theorem xi_bounded (h : XiGood ξ) (B : ℝ) : ∃ C, ∀ A : Mat k, frob A ≤ B → |ξ A| ≤ C := by
  obtain ⟨C, hC⟩ := (frob_ball_compact (k := k) B).exists_bound_of_continuousOn
    h.smooth.continuous.continuousOn
  exact ⟨C, fun A hA => hC (Matrix.of.symm A) hA⟩

theorem xi_path_integrable (h : XiGood ξ) {p : Path k} (hp : L2P p) {B : ℝ}
    (hB : ∀ s ∈ unitTime, frob (p s) ≤ B) : IntegrableOn (fun s => ξ (p s)) unitTime := by
  obtain ⟨C, hC⟩ := xi_bounded h B
  exact Integrable.of_bound (xi_path_meas h hp) C
    ((ae_restrict_mem unitTime_meas).mono fun s hs => hC _ (hB s hs))

theorem pathEnergy_lip (h : XiGood ξ) (B : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ p p' : Path k, L2P p → L2P p' → (∀ s ∈ unitTime, frob (p s) ≤ B) →
      (∀ s ∈ unitTime, frob (p' s) ≤ B) →
        |pathEnergy ξ p - pathEnergy ξ p'| ≤ L * normTwo (p - p') := by
  obtain ⟨L, hL0, hL⟩ := xi_lip h B
  refine ⟨L, hL0, fun p p' hp hp' hB hB' => ?_⟩
  have e1 : pathEnergy ξ p - pathEnergy ξ p' = ∫ s in unitTime, (ξ (p s) - ξ (p' s)) :=
    (integral_sub (xi_path_integrable h hp hB) (xi_path_integrable h hp' hB')).symm
  rw [e1]
  refine (abs_integral_le_integral_abs).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (normOne_le_normTwo (hp.sub hp')) hL0))
  rw [normOne, ← integral_const_mul]
  exact setIntegral_mono_on
    ((xi_path_integrable h hp hB).sub (xi_path_integrable h hp' hB')).abs
    ((frob_integrable (hp.sub hp')).const_mul L) unitTime_meas
    fun s hs => hL _ _ (hB s hs) (hB' s hs)

theorem pathEnergy_tendsto (h : XiGood ξ) {p : ℕ → Path k} {p' : Path k} {B : ℝ}
    (hp : ∀ n, L2P (p n)) (hB : ∀ n, ∀ s ∈ unitTime, frob (p n s) ≤ B)
    (hlim : ∀ᵐ s ∂volume.restrict unitTime, Tendsto (fun n => p n s) atTop (𝓝 (p' s))) :
    Tendsto (fun n => pathEnergy ξ (p n)) atTop (𝓝 (pathEnergy ξ p')) := by
  obtain ⟨C, hC⟩ := xi_bounded h B
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => xi_path_meas h (hp n)) (integrable_const C) (fun n => ?_)
    (hlim.mono fun s hs => ((xi_continuous h).tendsto (p' s)).comp hs)
  exact (ae_restrict_mem unitTime_meas).mono fun s hs => hC _ (hB n s hs)

theorem gradPath_apply (ξ : Mat k → ℝ) (p : Path k) {s : ℝ} (hs : s ∈ unitTime) :
    gradPath ξ p s = gradSym ξ (p s) := indicator_of_mem hs _

theorem gradPath_qinf (h : XiGood ξ) {p : Path k} (hp : Qinf p) : Qinf (gradPath ξ p) := by
  obtain ⟨hp, B, hB⟩ := hp
  obtain ⟨C, hC⟩ := (frob_ball_compact (k := k) B).exists_bound_of_continuousOn
    (frob_continuous.comp (gradSym_continuous h)).continuousOn
  refine ⟨⟨fun s hs => indicator_of_notMem hs _, fun s hs => ⟨?_, ?_⟩, fun s hs r hr hsr => ?_⟩,
    C, fun s hs => ?_⟩
  · have h1 : ContinuousWithinAt (fun s => gradSym ξ (p s)) (Ici s) s :=
      (gradSym_continuous h).continuousAt.comp_continuousWithinAt (hp.2.1 s hs).1
    refine h1.congr_of_eventuallyEq ?_ (gradPath_apply ξ p hs)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)]
      with r h1 h2
    exact gradPath_apply ξ p ⟨hs.1.trans h1, h2⟩
  · rw [gradPath_apply ξ p hs]; exact gradSym_posSemidef h (hp.psd s)
  · rw [gradPath_apply ξ p hs, gradPath_apply ξ p hr]
    exact gradSym_mono h (hp.psd s) (hp.2.2 s hs r hr hsr)
  · rw [gradPath_apply ξ p hs]
    exact (le_abs_self _).trans (hC (Matrix.of.symm (p s)) (hB s hs))

/-- The first order expansion from below, uniform on bounded sets of paths. -/
theorem pathEnergy_expand (h : XiGood ξ) (B : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ p p' : Path k, Qinf p → Qinf p' → (∀ s ∈ unitTime, frob (p s) ≤ B) →
      (∀ s ∈ unitTime, frob (p' s) ≤ B) →
        pathEnergy ξ p + pair (gradPath ξ p) (p' - p) - M * normTwo (p' - p) ^ 2 ≤
          pathEnergy ξ p' := by
  obtain ⟨M, hM0, hM⟩ := xi_taylor h B
  refine ⟨M, hM0, fun p p' hp hp' hB hB' => ?_⟩
  have hd := hp'.l2.sub hp.l2
  have i1 := xi_path_integrable h hp.l2 hB
  have i2 := dotM_integrable (gradPath_qinf h hp).l2 hd
  have i3 := (dotM_integrable hd hd).const_mul M
  have e1 := integral_sub (i1.add i2) i3
  have e2 := integral_add i1 i2
  simp only [Pi.add_apply] at e1 e2
  rw [normTwo_sq, pathEnergy, pair, pair, ← integral_const_mul, ← e2, ← e1, pathEnergy]
  refine setIntegral_mono_on ((i1.add i2).sub i3) (xi_path_integrable h hp'.l2 hB') unitTime_meas
    fun s hs => ?_
  have h1 := (abs_le.1 (hM (p s) (p' s - p s) ((hp'.ordered.symm s).sub (hp.ordered.symm s))
    (hB s hs) (by rw [add_sub_cancel]; exact hB' s hs))).1
  rw [add_sub_cancel] at h1
  simp only [Pi.add_apply, Pi.sub_apply, gradPath_apply ξ p hs]
  linarith

end SpinGlass
