-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfGridLimit

/-! The solution at time zero, and continuity of the initial value in the law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

/-- At time zero the solution is `φ_ν`. -/
theorem solution_zero (hk : 0 < k) (chi22 : CHI_Lemma_2_2) {lam : Measure (Vec k)} [IsProbabilityMeasure lam]
    (hlam : InUnitBall lam) {ν : Measure (Vec k)} (hν : ν ∈ LawsOn lam) {ξ : Mat k → ℝ}
    {f : ℝ → Path k → ℝ} (hf : IsHJSolution ξ ν f) {q : Path k} (hq : Q2 q) :
    f 0 q = phi ν q := by
  rcases hf with ⟨u, hu, hlim⟩
  have hlip := (chi22 k hk lam hlam ν hν).2.2.1
  have hzero :
      Tendsto (fun K : ℕ => ‖u K 0 (UGrid.proj K q) - phi ν q‖)
        atTop (𝓝 0) := by
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun K => norm_nonneg _) ?_
      (UGrid.lift_proj_tendsto hq)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with K hK
    have hlift : Qinf (UGrid.lift (UGrid.proj K q)) :=
      UGrid.lift_qinf hK (UGrid.proj_mem hK hq)
    rw [(hu K hK).2.2.2 _ (UGrid.proj_mem hK hq), Real.norm_eq_abs]
    exact (hlip _ _ hlift.q2.1 hq.1).trans
      (normOne_le_normTwo (hlift.l2.sub hq.l2))
  have hphi :
      Tendsto (fun K : ℕ => u K 0 (UGrid.proj K q))
        atTop (𝓝 (phi ν q)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hzero
  exact tendsto_nhds_unique (hlim 0 (le_refl _) q hq) hphi

theorem phi_tendsto (hk : 0 < k) (chi22 : CHI_Lemma_2_2) (chi52 : CHI_Definition_5_2)
    (chi61 : CHI_Proposition_6_1) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Mat k → ℝ} {X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ}
    (hξ : CovarianceAssumptions ξ X P) {lam : Measure (Vec k)} [IsProbabilityMeasure lam]
    (hlam : InUnitBall lam) {ν : Measure (Vec k)} (hν : ν ∈ LawsOn lam)
    {η : ℕ → Measure (Vec k)} (hη : ∀ i, η i ∈ LawsOn lam)
    (hW : Tendsto (fun i => wasserstein (η i) ν) atTop (𝓝 0)) {q : Path k} (hq : Q2 q) :
    Tendsto (fun i => phi (η i) q) atTop (𝓝 (phi ν q)) := by
  classical
  have hex : ∀ μ ∈ LawsOn lam, ∃ g : ℝ → Path k → ℝ, IsHJSolution ξ μ g := by
    intro μ hμ
    exact (chi52 k hk Ω P ξ X lam hξ hlam μ hμ).2
  choose g hg using hex
  let F : Measure (Vec k) → ℝ → Path k → ℝ :=
    fun μ => if h : μ ∈ LawsOn lam then g μ h else fun _ _ => 0
  have hF : ∀ μ ∈ LawsOn lam, IsHJSolution ξ μ (F μ) := by
    intro μ hμ
    simpa only [F, dif_pos hμ] using hg μ hμ
  have hlim :=
    (chi61 k hk Ω P ξ X lam hξ hlam F hF).2
      0 (le_refl _) q hq ν hν η hη hW
  have hseq :
      (fun i : ℕ => F (η i) 0 q) = (fun i : ℕ => phi (η i) q) := by
    funext i
    exact solution_zero hk chi22 hlam (hη i) (hF (η i) (hη i)) hq
  have hinit : F ν 0 q = phi ν q :=
    solution_zero hk chi22 hlam hν (hF ν hν) hq
  rw [hseq, hinit] at hlim
  exact hlim

end SpinGlass
