-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphExist
public import SpinGlass.Proofs.SphProfile
public import SpinGlass.Proofs.SphCross
public import SpinGlass.Proofs.SphRowFacts

/-! The overlap law on a sphere, for every random measure with the cavity formula, the
conditional field laws and the flip invariance. This is the extension of [ALoverlap,
Proposition 6.1] from limits of the SK model that Section 6 of the paper needs. It is
proved here and is not an input. The definitions `IsFieldLaw` and `SphereModel` are in
`SphDefs`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

theorem exists_fieldLaw (C : Cited) {β : ℝ} (hβ : 0 < β) {μ : ProbabilityMeasure Level}
    (hμ : IsParisiMeasure β μ) {Q : Level} (hQ : IsGreatest (μ : Measure Level).support Q) :
    ∃ p, IsFieldLaw β μ Q p := by
  exact Sph.fieldLaw_exists C hβ μ Q

/-- The conditional law of a new absolute overlap, ultrametricity, and the sign rule. -/
theorem sphere_law (C : Cited) {β : ℝ} (hβ : 0 < β) {μ : ProbabilityMeasure Level}
    (hμ : IsParisiMeasure β μ) {Q : Level} (hQ : IsGreatest (μ : Measure Level).support Q)
    (hQ0 : 0 < (Q : ℝ)) {p : ℝ → Measure (ℝ × ℝ)} (hp : IsFieldLaw β μ Q p)
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
    {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil} (M : SphereModel β Q p P₁ P₂ G Y G') :
    (∀ n : ℕ, 1 ≤ n → ∀ (F : ({a : Pair // a.1.2 < n} → ℝ) → ℝ) (ψ : ℝ → ℝ),
      boundedBorel F → boundedBorel ψ →
      ∫ z, F (fun a => gram z.2 a.1.1.1 a.1.1.2) * ψ |gram z.2 0 n| ∂sampled (P₁.prod P₂) G' =
        1 / (n : ℝ) * ((∫ z, F (fun a => gram z.2 a.1.1.1 a.1.1.2) ∂sampled (P₁.prod P₂) G') *
          ∫ q, ψ q ∂(μ : Measure Level)) +
        1 / (n : ℝ) * ∑ l ∈ Finset.Ico 1 n,
          ∫ z, F (fun a => gram z.2 a.1.1.1 a.1.1.2) * ψ |gram z.2 0 l|
            ∂sampled (P₁.prod P₂) G') ∧
    ∀ᵐ z ∂sampled (P₁.prod P₂) G', ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
      min |gram z.2 i j| |gram z.2 i k| ≤ |gram z.2 j k| ∧
      (gram z.2 i j ≠ 0 → gram z.2 i k ≠ 0 → gram z.2 j k ≠ 0 ∧
        SignType.sign (gram z.2 j k) =
          SignType.sign (gram z.2 i j) * SignType.sign (gram z.2 i k)) := by
  have hle := Sph.ae_le_top hQ
  obtain ⟨Ω₀, _, P₀, W, _, hW, hWm, hWc⟩ := Sph.exists_brownian
  obtain ⟨X, hX⟩ := Sph.exists_flow C hβ μ hW hWm hWc
  have hl := Sph.pair_facts C hβ hp hX
  obtain ⟨f, hf, hP⟩ := Sph.exists_profile C hβ hμ hQ hQ0 hp
  set L : Measure Matrices := (sampled (P₁.prod P₂) G').map fun z => gram z.2 with hLdef
  have hgram : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => gram z.2 :=
    Sph.measurable_gram.comp measurable_snd
  have hL : Sph.Overlaps Q L := Sph.overlaps_of_model hQ0 M
  have hC : ∀ m, Sph.Cross Q L (Sph.crossMean p (f m)) (Sph.fieldMean β p (f m)) :=
    fun m => Sph.cross_of_model hβ hQ0 hp.1 hp.2.1 hl M (hf m)
  have hT : Sph.Cross Q L (Sph.crossMean p Real.tanh) (Sph.fieldMean β p Real.tanh) :=
    Sph.cross_of_model hβ hQ0 hp.1 hp.2.1 hl M Sph.test_tanh
  have hR := Sph.row_identities hQ0 hle hL hP hC
  have h2 := Sph.square_identity hQ0 hL hT (fun t ht => Sph.tanh_cross C hβ hμ hQ hQ0 hp ht)
    (Sph.tanh_diag C hβ hμ hQ hQ0 hp)
  refine ⟨fun n hn F ψ hF hψ => ?_, ?_⟩
  · have hF' := Sph.old_of_pairs (n := n) hF
    have h := Sph.row_law hQ0 hle hL hR h2 hn hF' hψ
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hFm : Measurable fun R : Matrices =>
        F fun a : {a : Pair // a.1.2 < n} => R a.1.1.1 a.1.1.2 := hF'.1.1
    have hrow (k : ℕ) : ∫ R : Matrices,
        (F fun a : {a : Pair // a.1.2 < n} => R a.1.1.1 a.1.1.2) * ψ |R 0 k| ∂L =
        ∫ z, (F fun a : {a : Pair // a.1.2 < n} => gram z.2 a.1.1.1 a.1.1.2) *
          ψ |gram z.2 0 k| ∂sampled (P₁.prod P₂) G' :=
      integral_map hgram.aemeasurable (hFm.mul (hψ.1.comp (measurable_abs.comp
        ((measurable_pi_apply k).comp (measurable_pi_apply 0))))).aestronglyMeasurable
    have hone : ∫ R : Matrices, (F fun a : {a : Pair // a.1.2 < n} => R a.1.1.1 a.1.1.2) ∂L =
        ∫ z, (F fun a : {a : Pair // a.1.2 < n} => gram z.2 a.1.1.1 a.1.1.2)
          ∂sampled (P₁.prod P₂) G' :=
      integral_map hgram.aemeasurable hFm.aestronglyMeasurable
    rw [hrow n, hone, Finset.sum_congr rfl fun k _ => hrow k] at h
    refine mul_left_cancel₀ hn' (h.trans ?_)
    field_simp
  · have hs := Sph.sign_rule hQ0 hL hP hC
    have hu := Sph.ultrametric hQ0 hL hP hC
    have hs' := ae_of_ae_map hgram.aemeasurable hs
    have hu' := ae_of_ae_map hgram.aemeasurable hu
    filter_upwards [hs', hu'] with z h₁ h₂ i j k hij hik hjk
    exact ⟨h₂ i j k hij hik hjk, h₁ i j k hij hik hjk⟩

end SpinGlass
