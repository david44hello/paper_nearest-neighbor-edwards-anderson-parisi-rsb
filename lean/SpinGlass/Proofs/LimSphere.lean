-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimPairLaw
public import SpinGlass.Proofs.LimRadius
public import SpinGlass.Proofs.LimAe

/-! The limit model on the sphere. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}

theorem sphere_model (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ) {Q : Level}
    (hQ : IsGreatest (μ : Measure Level).support Q) (hQ0 : 0 < (Q : ℝ))
    (hI : Identities β μ P₁ P₂ G Y G') {p : ℝ → Measure (ℝ × ℝ)} (hp : IsFieldLaw β μ Q p) :
    SphereModel β Q p P₁ P₂ G Y G' := by
  obtain ⟨h1, h2⟩ := radius C hβ hμ hQ hQ0 hI
  refine ⟨hI.measG, h2, hI.field.meas, hI.field.gauss, hI.measG', ?_,
    fun i j hij F ψ hF hψ => pair_field C hβ hμ hQ hI h1 hp hij hF hψ, fun ε => ?_⟩
  · filter_upwards [hI.cavity, Measure.quasiMeasurePreserving_fst.ae h2] with z hz hs
    rw [hz]
    refine withDensity_congr_ae ?_
    set a : ℝ := Real.exp (β ^ 2 * (1 - Q) / 2) with ha
    have hw : weight β (Y z.2) =ᵐ[(G z.1 : Measure Hil)] fun v => a * Real.cosh (Y z.2 v) := by
      filter_upwards [hs] with v hv
      rw [weight, hv]
    have hint : ∫ v, weight β (Y z.2) v ∂(G z.1 : Measure Hil) =
        a * ∫ v, Real.cosh (Y z.2 v) ∂(G z.1 : Measure Hil) := by
      rw [integral_congr_ae hw, integral_const_mul]
    filter_upwards [hw] with v hv
    rw [hint, hv, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  · have hb := cavity_ball hI.toCavity
    let j : Arr → Pair → ℝ := fun r p => r p
    have hj : Measurable j := Measurable.of_eval fun p =>
      measurable_subtype_coe.comp (measurable_pi_apply p)
    have ha : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => arrOf z.2 :=
      measurable_arrOf.comp measurable_snd
    have hs : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => signFlip ε (arrOf z.2) :=
      measurable_signFlip.comp (ha.prodMk measurable_const)
    have h3 := congrArg (Measure.map j) (hI.flip ε)
    rw [Measure.map_map hj hs, Measure.map_map hj ha] at h3
    refine Eq.trans (Measure.map_congr ?_) (h3.trans (Measure.map_congr ?_))
    · filter_upwards [hb] with z hz
      funext p
      change _ = signVal (ε p.1.1) * signVal (ε p.1.2) * (arrOf z.2 p : ℝ)
      rw [arrOf_apply hz]; rfl
    · filter_upwards [hb] with z hz
      funext p
      exact arrOf_apply hz p

end SpinGlass.Cav
