-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimMain

/-! Section 6.4: the limit of the averaged law of the local overlap array, and the
identities of the limiting signed array. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable {β : ℝ} {μ : ProbabilityMeasure Level}

/-- At a uniform root the local overlap array converges in law to the signed cascade array. -/
theorem root_array (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (N : ℕ → Network) (hN : diffuse N) (F : Arr → ℝ) (hF : Continuous F) :
    Tendsto (fun m => avg (N m) fun o => arrayMean β (N m) ![o] fun R => F (R 0)) atTop
      (𝓝 (∫ r, F r ∂(signedLaw μ : Measure Arr))) := by
  haveI := Cav.polishSpace_arr
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hN' : diffuse fun m => N (ns m) := fun ε hε => hns.eventually (hN ε hε)
  obtain ⟨φ, Ω₂, _, P₁, P₂, _, _, G, Y, G', Q, p, -, hQ, hQ0, hp, M, h⟩ :=
    Cav.exists_sphere C hβ hμ hN'
  refine ⟨φ, ?_⟩
  have h1 := Cav.model_law C (one_pos.trans hβ) hμ hQ hQ0 hp M
  have hm : Measurable fun z : (Arr × Ω₂) × (ℕ → Hil) => Cav.arrOf z.2 :=
    Cav.measurable_arrOf.comp measurable_snd
  rw [← h1, integral_map hm.aemeasurable hF.measurable.aestronglyMeasurable]
  exact h F hF

/-- Mean-field networks of growing size. -/
private theorem diffuse_meanField : diffuse fun m => meanField (m + 1) m.succ_pos := fun ε hε => by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [h.eventually (gt_mem_nhds hε)] with m hm x y
  have h1 : (meanField (m + 1) m.succ_pos).S x y = 1 / ((m : ℝ) + 1) := by
    simp [meanField]
  rw [h1]
  exact hm.le

/-- The identities of the limiting signed array: the law of a new absolute overlap given the
first `n` samples (for `n = 1` this is the marginal law `μ`), ultrametricity, and the sign rule. -/
theorem signed_identities (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) :
    (∀ n : ℕ, 1 ≤ n → ∀ (F : ({p : Pair // p.1.2 < n} → Set.Icc (-1 : ℝ) 1) → ℝ) (ψ : Level → ℝ),
      boundedBorel F → boundedBorel ψ →
      ∫ r, F (past n r) * ψ (magnitude (r (rowPair (n - 1)))) ∂(signedLaw μ : Measure Arr) =
        1 / (n : ℝ) * ((∫ r, F (past n r) ∂(signedLaw μ : Measure Arr)) *
          ∫ q, ψ q ∂(μ : Measure Level)) +
        1 / (n : ℝ) * ∑ l ∈ Finset.range (n - 1),
          ∫ r, F (past n r) * ψ (magnitude (r (rowPair l))) ∂(signedLaw μ : Measure Arr)) ∧
    ∀ᵐ r ∂(signedLaw μ : Measure Arr), ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
      min |entry r i j| |entry r i k| ≤ |entry r j k| ∧
      (entry r i j ≠ 0 → entry r i k ≠ 0 →
        SignType.sign (entry r j k) = SignType.sign (entry r i j) * SignType.sign (entry r i k)) := by
  obtain ⟨φ, Ω₂, _, P₁, P₂, _, _, G, Y, G', Q, p, -, hQ, hQ0, hp, M, -⟩ :=
    Cav.exists_sphere C hβ hμ diffuse_meanField
  have hβ0 := one_pos.trans hβ
  have h1 := Cav.model_law C hβ0 hμ hQ hQ0 hp M
  have h2 := sphere_law C hβ0 hμ hQ hQ0 hp M
  exact Cav.identities_of_model h1 ((Cav.model_ball M).mono fun _ h i => (h i).2) h2.1 h2.2

end SpinGlass
