-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Defs.HopfInputs
public import SpinGlass.Paper.PathConvexity
public import SpinGlass.Proofs.HopfXi
public import SpinGlass.Proofs.HopfGood
public import SpinGlass.Proofs.HopfLimit
public import SpinGlass.Proofs.HopfMaxExists
public import SpinGlass.Proofs.HopfMaxPoint
public import SpinGlass.Proofs.StepLimits

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass

/-- The limits over step paths in `freeEnergy` and `phi` exist, for `k ≥ 1`, the covariance
assumptions and a probability `λ` on the closed unit ball. Let `q` be an integrable path of the
cone. (1) The filter of the step paths that tend to `q` in `L¹` is not trivial. (2) Along it
`stepFreeEnergy` converges to `freeEnergy`, for every `N` and `t ≥ 0`. (3) Along it `stepPhi`
converges to `phi`, for every law `ν` on the support of `λ`. (4) For such `ν` the supremum in
`stepPhi` is, on every step path, over a set that is bounded above. Hypotheses of the whole
statement: `CHI_Lemma_2_1`, used for (2), and `CHI_Lemma_2_2`, used for (3). Its last part gives (4)
directly. -/
theorem step_limits
    (chi21 : CHI_Lemma_2_1) (chi22 : CHI_Lemma_2_2)
    {k : ℕ} (hk : 0 < k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Mat k → ℝ} {X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ} (hξ : CovarianceAssumptions ξ X P)
    {lam : Measure (Vec k)} [IsProbabilityMeasure lam] (hlam : InUnitBall lam) :
    (∀ q : Path k, Q1 q →
      (comap (fun l : {l : Grid k // l.Valid} => normOne (l.1.path - q)) (𝓝 0)).NeBot) ∧
    (∀ N, ∀ t, 0 ≤ t → ∀ q, Q1 q →
      Tendsto (fun l : {l : Grid k // l.Valid} => stepFreeEnergy ξ X P lam N t l.1)
        (comap (fun l : {l : Grid k // l.Valid} => normOne (l.1.path - q)) (𝓝 0))
        (𝓝 (freeEnergy ξ X P lam N t q))) ∧
    (∀ ν ∈ LawsOn lam, ∀ q, Q1 q →
      Tendsto (fun l : {l : Grid k // l.Valid} => stepPhi ν l.1)
        (comap (fun l : {l : Grid k // l.Valid} => normOne (l.1.path - q)) (𝓝 0))
        (𝓝 (phi ν q))) ∧
    (∀ ν ∈ LawsOn lam, ∀ l : Grid k, l.Valid →
      BddAbove (Set.range fun h : {h : Vec k → ℝ // BoundedBorel h} => lawObjective ν l h.1)) := by
  refine ⟨fun q hq => steps_neBot hq, fun N t ht q hq => ?_, fun ν hν q hq => ?_, fun ν hν l hl => ?_⟩
  · exact stepLimit_tendsto (stepFreeEnergy ξ X P lam N t) (chi21 k hk Ω P ξ X lam hξ hlam N t ht) hq
  · exact stepLimit_tendsto (stepPhi ν) (chi22 k hk lam hlam ν hν).2.2.2.2.1 hq
  · refine ⟨normOne l.path, ?_⟩
    rintro _ ⟨h, rfl⟩
    exact (chi22 k hk lam hlam ν hν).2.2.2.2.2 h.1 h.2 l hl

/-- Theorem 3.1. For every `t ≥ 0` and `q ∈ 𝒬₂` the self-overlap-corrected enriched free energy
converges to `min_ν {Ent(ν | λ) + f^ν(t, q)}` over the laws on the support of `λ`, where `f^ν(t, q)`
is the Hopf value (3.1). The value `f^ν(t, q)` is a real number and the minimum is attained.
Hypotheses: `k ≥ 1`, the covariance assumptions on `ξ` and `X_N`, `λ` is a probability on the closed
unit ball, and six public results of others (`CHI_...`, `CX_...`). -/
theorem hopf_formula
    (chi11 : CHI_Theorem_1_1) (chi22 : CHI_Lemma_2_2)
    (chi52 : CHI_Definition_5_2) (chi61 : CHI_Proposition_6_1) (cx22 : CX_Theorem_2_2) (cxB1 : CX_Proposition_B_1)
    {k : ℕ} (hk : 0 < k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Mat k → ℝ} {X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ} (hξ : CovarianceAssumptions ξ X P)
    {lam : Measure (Vec k)} [IsProbabilityMeasure lam] (hlam : InUnitBall lam)
    {t : ℝ} (ht : 0 ≤ t) {q : Path k} (hq : Q2 q) :
    (∀ ν ∈ LawsOn lam, hopfValue ξ ν t q ≠ ⊥ ∧ hopfValue ξ ν t q ≠ ⊤) ∧
    ∃ m : ℝ,
      IsLeast {v : EReal | ∃ ν ∈ LawsOn lam, v = entropy ν lam + hopfValue ξ ν t q} (m : EReal) ∧
      Tendsto (fun N => freeEnergy ξ X P lam N t q) atTop (𝓝 m) := by
  classical
  have hsol : ∀ ν ∈ LawsOn lam, ∃ f, IsHJSolution ξ ν f :=
    fun ν hν => (chi52 k hk Ω P ξ X lam hξ hlam ν hν).2
  let f : Measure (Vec k) → ℝ → Path k → ℝ := fun ν =>
    if h : ν ∈ LawsOn lam then (hsol ν h).choose else fun _ _ => 0
  have hf : ∀ ν ∈ LawsOn lam, IsHJSolution ξ ν (f ν) := fun ν hν => by
    simp only [f, dite_eq_left hν]; exact (hsol ν hν).choose_spec
  have heq : ∀ ν ∈ LawsOn lam, ((f ν t q : ℝ) : EReal) = hopfValue ξ ν t q := fun ν hν =>
    hopf_of_solution hk cx22 cxB1 hξ.good (phiGood hk chi22 chi52 chi61 hξ hlam hν) (hf ν hν) ht hq
  refine ⟨fun ν hν => ?_, ?_⟩
  · rw [← heq ν hν]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · obtain ⟨m, hm, hlim⟩ := chi11 k hk Ω P ξ X lam hξ hlam f hf t ht q hq
    refine ⟨m, ?_, hlim⟩
    have hset : {v : EReal | ∃ ν ∈ LawsOn lam, v = entropy ν lam + hopfValue ξ ν t q}
        = {v : EReal | ∃ ν ∈ LawsOn lam, v = entropy ν lam + (f ν t q : ℝ)} := by
      ext v
      exact exists_congr fun ν => and_congr_right fun hν => by rw [heq ν hν]
    rw [hset]; exact hm

/-- Proposition 3.2, with the gradient `g_ν` defined before it. For a law `ν` on the support of `λ`
there is a map `g` on `𝒬₂` that satisfies (3.2), has values in `𝒬_∞` between `0` and `D_ν`, and is
unique almost everywhere among the fields of symmetric matrices in `L²`. For every `t ≥ 0` and `q ∈
𝒬₂` the Hopf value is the attained maximum of `φ_ν(y) + ⟨q - y, g(y)⟩ + t H(g(y))` over `y ∈ 𝒬₂`.
The maximum is also attained among the `y` that solve the fixed-point equation (3.4), have `y - q ∈
𝒬_∞`, and satisfy the stated bound. Hypotheses: as in Theorem 3.1, but only the three results
`CHI_Lemma_2_2`, `CHI_Definition_5_2` and `CHI_Proposition_6_1`. -/
theorem single_maximum
    (chi22 : CHI_Lemma_2_2) (chi52 : CHI_Definition_5_2)
    (chi61 : CHI_Proposition_6_1)
    {k : ℕ} (hk : 0 < k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Mat k → ℝ} {X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ} (hξ : CovarianceAssumptions ξ X P)
    {lam : Measure (Vec k)} [IsProbabilityMeasure lam] (hlam : InUnitBall lam)
    {ν : Measure (Vec k)} (hν : ν ∈ LawsOn lam) :
    ∃ g : Path k → Path k,
      -- the gradient (3.2), its bounds and its uniqueness
      (∀ y, Q2 y → IsSlope ν y (g y) ∧ Qinf (g y) ∧
        (∀ s ∈ unitTime, (secondMoment ν - g y s).PosSemidef) ∧
        ∀ p, SymL2 p → IsSlope ν y p → p =ᵐ[volume.restrict unitTime] g y) ∧
      ∀ t, 0 ≤ t → ∀ q, Q2 q →
        -- the attained maximum (3.3)
        IsGreatest {v : EReal | ∃ y, Q2 y ∧ v = (trialValue ξ ν t q y (g y) : ℝ)}
          (hopfValue ξ ν t q) ∧
        -- a maximizer with (3.4) and with the bound on `y - q`
        IsGreatest {v : EReal | ∃ y, Q2 y ∧
            (∀ s ∈ unitTime, y s = q s + t • gradSym ξ (g y s)) ∧
            Qinf (y - q) ∧
            (∃ M, IsGreatest {m | ∃ A : Mat k, A.PosSemidef ∧ (secondMoment ν - A).PosSemidef ∧
                m = frob (gradSym ξ A)} M ∧ ∀ s ∈ unitTime, frob (y s - q s) ≤ t * M) ∧
            v = (trialValue ξ ν t q y (g y) : ℝ)}
          (hopfValue ξ ν t q) := by
  classical
  have hX := hξ.good
  have hφ := phiGood hk chi22 chi52 chi61 hξ hlam hν
  let g : Path k → Path k := fun y => if h : Q2 y then (hφ.slope y h).choose else 0
  have hg : ∀ y, Q2 y → OrderedPath (g y) ∧
      (∀ s ∈ unitTime, (secondMoment ν - g y s).PosSemidef) ∧ IsSlope ν y (g y) := fun y hy => by
    simp only [g, dite_eq_left hy]; exact (hφ.slope y hy).choose_spec
  have hgi : ∀ y, Q2 y → Qinf (g y) := fun y hy => box_qinf (hg y hy).1 (hg y hy).2.1
  refine ⟨g, fun y hy => ⟨(hg y hy).2.2, hgi y hy, (hg y hy).2.1, fun p hp hs => ?_⟩, ?_⟩
  · exact slope_unique hy hp ⟨Eventually.of_forall (hgi y hy).ordered.symm, (hgi y hy).l2⟩ hs
      (hg y hy).2.2
  intro t ht q hq
  obtain ⟨V, p, hVal, hp, hV, hA⟩ := hopf_attained hX hφ t hq
  have hmax : ∀ g W, Qinf g → InnerGE ξ ν t q W g → W ≤ V := fun g W hg hW => by
    have := innerGE_le_hopf hg hW
    rw [hVal] at this
    exact EReal.coe_le_coe_iff.mp this
  have hub : ∀ y, Q2 y → ((trialValue ξ ν t q y (g y) : ℝ) : EReal) ≤ hopfValue ξ ν t q :=
    fun y hy => innerGE_le_hopf (hgi y hy) (innerGE_slope hq hy (hgi y hy) (hg y hy).2.2)
  have hgr := gradPath_qinf hX hp
  set y := q + t • gradPath ξ p with hydef
  have hy : Q2 y := hq.add (hgr.q2.smul ht)
  have hfix : g y = p := max_fixed hX hφ ht hq hp hV hmax hA (hgi y hy) (hg y hy).2.2
  have hval : hopfValue ξ ν t q = (trialValue ξ ν t q y (g y) : ℝ) := by
    refine le_antisymm ?_ (hub y hy)
    rw [hVal, hfix]
    exact EReal.coe_le_coe_iff.mpr (hV y hy)
  have hys : ∀ s ∈ unitTime, y s = q s + t • gradSym ξ (g y s) := fun s hs => by
    rw [hfix, hydef]
    simp only [Pi.add_apply, Pi.smul_apply, gradPath, indicator_of_mem hs]
  have hyq : y - q = t • gradPath ξ p := by rw [hydef]; abel
  obtain ⟨M, hM⟩ := gradSym_max hX hφ.second_psd
  refine ⟨⟨⟨y, hy, hval⟩, ?_⟩, ⟨⟨y, hy, hys, ?_, ⟨M, hM, fun s hs => ?_⟩, hval⟩, ?_⟩⟩
  · rintro v ⟨y', hy', rfl⟩; exact hub y' hy'
  · rw [hyq]; exact hgr.smul ht
  · rw [hys s hs, add_sub_cancel_left, frob_smul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left
      (hM.2 ⟨g y s, (hg y hy).1.psd s, (hg y hy).2.1 s hs, rfl⟩) ht
  · rintro v ⟨y', hy', -, -, -, rfl⟩; exact hub y' hy'

end SpinGlass
