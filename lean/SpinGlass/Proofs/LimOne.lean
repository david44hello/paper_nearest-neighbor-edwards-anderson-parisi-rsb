-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimPower
public import SpinGlass.Proofs.LimCoef
public import SpinGlass.Proofs.LimAe

/-! The conditional moments of one magnetization. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}
  {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {W₀ : ℝ≥0 → Ω₀ → ℝ} {X₀ : ℝ → Ω₀ → ℝ}

private theorem coef_eq (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (M : Sph.Model β μ P₀ W₀ X₀) {n : ℕ} (hn : 1 ≤ n) : ∃ c : ℝ × ℝ → ℝ,
      ContinuousOn c {x | |x.1| ≤ x.2 ∧ x.2 ≤ 1} ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, c (0, s) = ∫ ω, slopeU β μ s (X₀ s ω) ^ n ∂P₀) ∧
      ∀ r s : ℝ, |r| ≤ s → s ≤ 1 → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (W : Fin n → ℝ≥0 → Ω → ℝ) (X : Fin n → ℝ → Ω → ℝ),
        ScalarPaths P β μ (groupMatrix (fun _ => false) |r| s) W X ∧
          signMoment P X (fun _ => false) r Finset.univ = c (r, s) := by
  have hγ : Groups (fun _ : Fin n => false) n := ⟨hn, by simp, Or.inr fun _ => rfl⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨c, hc, h⟩ := C.replicaCoefficient β hβ μ hμ (Fin n) _ n hγ _ hne
  refine ⟨c, hc, fun s hs => ?_, fun r s hr hs => ?_⟩
  · obtain ⟨Ω, _, P, _, W, X, hX⟩ := exists_paths C hβ μ (fun _ : Fin n => false)
      (abs_nonneg (0 : ℝ)) (by simpa using hs.1 : |(0 : ℝ)| ≤ s) hs.2
    rw [← (h 0 s (by simpa using hs.1) hs.2 Ω P W X hX).2]
    have h1 := single_coef C hβ M (fun _ => rfl) hs hX Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rw [← h1]
    simp [groupSign]
  · obtain ⟨Ω, m, P, hP, W, X, hX⟩ := exists_paths C hβ μ (fun _ : Fin n => false)
      (abs_nonneg r) hr hs
    exact ⟨Ω, m, P, hP, W, X, hX, (h r s hr hs Ω P W X hX).1⟩

theorem scalar_moment_continuous (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (M : Sph.Model β μ P₀ W₀ X₀) (n : ℕ) :
    ContinuousOn (fun s : ℝ => ∫ ω, slopeU β μ s (X₀ s ω) ^ n ∂P₀) (Set.Icc 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using continuousOn_const
  · obtain ⟨c, hc, h1, -⟩ := coef_eq C hβ hμ M hn
    refine ContinuousOn.congr (f := fun s : ℝ => c (0, s)) ?_ fun s hs => (h1 s hs).symm
    exact hc.comp (by fun_prop) fun s hs => ⟨by simpa using hs.1, hs.2⟩

theorem one_moment (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hI : Identities β μ P₁ P₂ G Y G') (M : Sph.Model β μ P₀ W₀ X₀) (n : ℕ) {F : Arr → ℝ}
    (hF : boundedBorel F) :
    ∫ z, F (arrOf z.2) * mag Y z 0 ^ n ∂sampled (P₁.prod P₂) G' =
      ∫ z, F (arrOf z.2) * ∫ ω, slopeU β μ (‖z.2 0‖ ^ 2) (X₀ (‖z.2 0‖ ^ 2) ω) ^ n ∂P₀
        ∂sampled (P₁.prod P₂) G' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨c, hc, h1, h2⟩ := coef_eq C hβ hμ M hn
    have hγ : Groups (fun _ : Fin n => false) n := ⟨hn, by simp, Or.inr fun _ => rfl⟩
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have h3 := power_moment hI _ hγ hne hc h2 (Or.inl fun _ => rfl) hF
    simp only [Bool.false_eq_true, ite_false, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h3
    rw [h3]
    refine integral_congr_ae ?_
    filter_upwards [cavity_ball hI.toCavity] with z hz
    have h4 : ‖z.2 0‖ ^ 2 ≤ 1 := by nlinarith [hz 0, norm_nonneg (z.2 0)]
    rw [par, ite_eq_left fun _ => rfl, h1 _ ⟨sq_nonneg _, h4⟩]

end SpinGlass.Cav
