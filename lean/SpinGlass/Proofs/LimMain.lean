-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimPass
public import SpinGlass.Proofs.LimIdent
public import SpinGlass.Proofs.LimDirect
public import SpinGlass.Proofs.LimNoise
public import SpinGlass.Proofs.LimSphere
public import SpinGlass.Proofs.LimLaw
public import SpinGlass.Proofs.LimRead

/-! Along a subsequence the arrays converge to those of a model on a sphere. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level}

theorem exists_top (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) :
    ∃ Q : Level, IsGreatest (μ : Measure Level).support Q ∧ 0 < (Q : ℝ) := by
  obtain ⟨q, -, -, h0, -, -, -, -, -, -, hs⟩ := C.fullSupport β hβ μ hμ
  refine ⟨q, ?_, h0⟩
  rw [hs]
  exact ⟨le_refl (q : ℝ), fun s hs => hs⟩

theorem polishSpace_arr : PolishSpace Arr := by
  haveI : PolishSpace (Set.Icc (-1 : ℝ) 1) := isClosed_Icc.polishSpace
  infer_instance

/-- Means over the root and the neighbor of functions that do not see the neighbor. -/
theorem rootMean_const (N : Network) (f : Site N → Noise N → ℝ) :
    rootMean N (fun o _ g => f o g) = avg N fun o => ∫ g, f o g ∂noiseLaw N := by
  unfold rootMean
  congr 1; funext o
  rw [← Finset.sum_mul, N.row, one_mul]

theorem exists_sphere (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) {N : ℕ → Network}
    (hN : diffuse N) : ∃ (φ : ℕ → ℕ) (Ω₂ : Type) (_ : MeasurableSpace Ω₂) (P₁ : Measure Arr)
      (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁) (_ : IsProbabilityMeasure P₂)
      (G : Arr → ProbabilityMeasure Hil) (Y : Ω₂ → Hil → ℝ)
      (G' : Arr × Ω₂ → ProbabilityMeasure Hil) (Q : Level) (p : ℝ → Measure (ℝ × ℝ)),
      StrictMono φ ∧ IsGreatest (μ : Measure Level).support Q ∧ 0 < (Q : ℝ) ∧
      IsFieldLaw β μ Q p ∧ SphereModel β Q p P₁ P₂ G Y G' ∧ ∀ F : Arr → ℝ, Continuous F →
        Tendsto (fun m => avg (N (φ m)) fun o => arrayMean β (N (φ m)) ![o] fun R => F (R 0))
          atTop (𝓝 (∫ z, F (arrOf z.2) ∂sampled (P₁.prod P₂) G')) := by
  haveI := polishSpace_arr
  have h0 : 0 < β := one_pos.trans hβ
  obtain ⟨Q, hQ, hQ0⟩ := exists_top C hβ hμ
  obtain ⟨p, hp⟩ := exists_fieldLaw C h0 hμ hQ
  choose K hK using fun m => exists_freeLaw β (N m)
  obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq K
  have hN' : diffuse fun m => N (φ m) := fun ε hε => hφ.tendsto_atTop.eventually (hN ε hε)
  have hK' : ∀ m, IsFreeLaw β (N (φ m)) (K (φ m)) := fun m => hK (φ m)
  obtain ⟨G, hG, hb, hF⟩ := exists_directing C L (limit_gram hK' hL)
  obtain ⟨Ω₂, _, P₂, _, Y, hY⟩ := exists_field β
  obtain ⟨G', hc⟩ := exists_cavity (P₁ := (L : Measure Arr)) hG hb hY
  have h1 : CavityLimit β (fun m => N (φ m)) (L : Measure Arr) P₂ G Y :=
    cavity_limit C hβ hμ hN' hK' hL hG hb hY hF
  have h2 := spin_limit hN' hc h1
  have hI := identities_of_limit C hβ hμ hN' hc h1 h2
  refine ⟨φ, Ω₂, _, L, P₂, inferInstance, inferInstance, G, Y, G', Q, p, hφ, hQ, hQ0, hp,
    sphere_model C h0 hμ hQ hQ0 hI hp, fun F hF => ?_⟩
  have h3 := h2 F hF ∅
  simp only [Finset.prod_empty, mul_one] at h3
  refine h3.congr fun m => ?_
  exact rootMean_const (N (φ m)) fun o g =>
    ∫ σ, F (localArray (N (φ m)) o σ) ∂(replicas β (N (φ m)) g : Measure (ℕ → Spin (N (φ m))))

end SpinGlass.Cav
