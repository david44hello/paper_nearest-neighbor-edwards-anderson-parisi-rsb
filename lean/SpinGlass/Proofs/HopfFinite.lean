-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Paper.PathConvexity
public import SpinGlass.Proofs.HopfCone

/-! For a finite law the constrained functional is `ψ_ν` minus a constant. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

namespace FiniteLaw

/-- The finite law as a measure. -/
def toMeasure (ν : FiniteLaw k) : Measure (Vec k) :=
  ∑ s ∈ ν.supp, ENNReal.ofReal (ν.weight s) • Measure.dirac s

theorem integral_toMeasure (ν : FiniteLaw k) (f : Vec k → ℝ) :
    ∫ s, f s ∂ν.toMeasure = ∑ s ∈ ν.supp, ν.weight s * f s := by
  have hae : ∀ s : Vec k, f =ᵐ[Measure.dirac s] fun _ => f s := fun s => by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := ({s} : Set (Vec k))ᶜ) ?_ ?_
    · intro x hx hxs
      exact hx (congrArg f (Set.mem_singleton_iff.mp hxs))
    · simp
  unfold toMeasure
  rw [integral_finset_sum_measure]
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (le_of_lt (ν.pos s hs)),
      integral_congr_ae (hae s)]
    simp
  · intro s _
    exact ((integrable_const (f s)).congr (hae s).symm).smul_measure ENNReal.ofReal_ne_top

theorem lawsOn (ν : FiniteLaw k) {lam : Measure (Vec k)} (h : ∀ s ∈ ν.supp, s ∈ lam.support) :
    ν.toMeasure ∈ LawsOn lam := by
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [toMeasure, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun s hs => le_of_lt (ν.pos s hs), ν.total,
      ENNReal.ofReal_one]
  · simp only [toMeasure, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun s hs => ?_
    simp [h s hs]

theorem second_eq (ν : FiniteLaw k) : secondMoment ν.toMeasure = ν.second := by
  ext i j
  have hsum : ∀ t : Finset (Vec k),
      (∑ s ∈ t, ν.weight s • outer s s) i j = ∑ s ∈ t, (ν.weight s • outer s s) i j := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  simp only [secondMoment, FiniteLaw.second, Matrix.of_apply, ν.integral_toMeasure]
  rw [hsum ν.supp]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [outer]

/-- The shift of the terminal field by `log ν_s - sᵀ q(1-) s`. -/
theorem lawObjective_eq (ν : FiniteLaw k) (l : Grid k) (h : Vec k → ℝ) :
    lawObjective ν.toMeasure l h =
      dotM (Grid.last 0 l) ν.second
        - ν.objective l (fun s => h s + Real.log (ν.weight s) - dotM (Grid.last 0 l) (outer s s))
        - ∑ s ∈ ν.supp, ν.weight s * Real.log (ν.weight s) := by
  set Q := Grid.last 0 l
  set h' : Vec k → ℝ := fun s => h s + Real.log (ν.weight s) - dotM Q (outer s s)
  have hterm : lawTerminal ν.toMeasure h Q = ν.terminal h' := by
    funext x
    unfold lawTerminal FiniteLaw.terminal
    rw [ν.integral_toMeasure]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    calc ν.weight s * Real.exp (h s + inner ℝ s x - dotM Q (outer s s))
        = Real.exp (Real.log (ν.weight s)) *
            Real.exp (h s + inner ℝ s x - dotM Q (outer s s)) := by
            rw [Real.exp_log (ν.pos s hs)]
      _ = Real.exp (Real.log (ν.weight s) + (h s + inner ℝ s x - dotM Q (outer s s))) := by
            rw [← Real.exp_add]
      _ = Real.exp (h' s + inner ℝ s x) := by
            congr 1
            dsimp only [h']
            ring
  have hdot : dotM Q ν.second = ∑ s ∈ ν.supp, ν.weight s * dotM Q (outer s s) := by
    have hsum : ∀ t : Finset (Vec k),
        dotM Q (∑ s ∈ t, ν.weight s • outer s s) = ∑ s ∈ t, ν.weight s * dotM Q (outer s s) := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, dotM_comm, dotM_zero_left]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, dotM_add_right, dotM_smul_right, ih, Finset.sum_insert ha]
    exact hsum ν.supp
  have hfield : ν.field h' = (∑ s ∈ ν.supp, ν.weight s * h s)
      + (∑ s ∈ ν.supp, ν.weight s * Real.log (ν.weight s))
      - ∑ s ∈ ν.supp, ν.weight s * dotM Q (outer s s) := by
    simp only [FiniteLaw.field, h', mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  unfold lawObjective FiniteLaw.objective
  rw [hterm, ν.integral_toMeasure, hdot, hfield]
  ring

end FiniteLaw

theorem finite_good (hk : 0 < k) (chi22 : CHI_Lemma_2_2) {lam : Measure (Vec k)} [IsProbabilityMeasure lam]
    (hlam : InUnitBall lam) (ν : FiniteLaw k) (h : ∀ s ∈ ν.supp, s ∈ lam.support) :
    PhiGood ν.toMeasure := by
  have hmem : ν.toMeasure ∈ LawsOn lam := ν.lawsOn h
  obtain ⟨hzero, _, hlip, hmono, _⟩ := chi22 k hk lam hlam ν.toMeasure hmem
  refine ⟨hzero, hlip, hmono, ?_⟩
  obtain ⟨ψ, p, hstep, hψlip, huniq, hslop, _, hrem, _, _⟩ := path_convexity ν
  set C : ℝ := ∑ s ∈ ν.supp, ν.weight s * Real.log (ν.weight s)
  have hgreat : ∀ l : Grid k, l.Valid →
      IsGreatest {c | ∃ g, BoundedBorel g ∧ c = lawObjective ν.toMeasure l g}
        (ν.stepValue l - C) := by
    intro l hl
    obtain ⟨⟨hstar, hmin⟩, _⟩ := hstep l hl
    have hinf : (⨅ h' : Vec k → ℝ, ν.objective l h') = ν.objective l hstar :=
      le_antisymm (ciInf_le ⟨ν.objective l hstar, by rintro _ ⟨h', rfl⟩; exact hmin h'⟩ hstar)
        (le_ciInf hmin)
    have hval : ν.stepValue l = dotM (Grid.last 0 l) ν.second - ν.objective l hstar := by
      rw [FiniteLaw.stepValue, hinf]
    constructor
    · classical
      let h₀ : Vec k → ℝ := fun s =>
        if s ∈ ν.supp then hstar s - Real.log (ν.weight s) + dotM (Grid.last 0 l) (outer s s)
        else 0
      refine ⟨h₀, ⟨?_, ?_⟩, ?_⟩
      · intro t _
        by_cases h0 : (0 : ℝ) ∈ t
        · refine MeasurableSet.of_compl ?_
          refine (ν.supp.finite_toSet.subset ?_).measurableSet
          intro x hx
          by_contra hxS
          have hx0 : h₀ x = 0 := if_neg (by simpa using hxS)
          exact hx (by simpa [hx0] using h0)
        · refine (ν.supp.finite_toSet.subset ?_).measurableSet
          intro x hx
          by_contra hxS
          have hx0 : h₀ x = 0 := if_neg (by simpa using hxS)
          exact h0 (by simpa [hx0] using hx)
      · refine ⟨∑ s ∈ ν.supp, |h₀ s|, fun x => ?_⟩
        by_cases hx : x ∈ ν.supp
        · exact Finset.single_le_sum (f := fun s => |h₀ s|) (fun _ _ => abs_nonneg _) hx
        · have hx0 : h₀ x = 0 := if_neg hx
          rw [hx0, abs_zero]
          exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      · symm
        rw [ν.lawObjective_eq l h₀]
        have hobj : ν.objective l
            (fun s => h₀ s + Real.log (ν.weight s) - dotM (Grid.last 0 l) (outer s s)) =
            ν.objective l hstar := by
          have heq : ∀ s ∈ ν.supp,
              h₀ s + Real.log (ν.weight s) - dotM (Grid.last 0 l) (outer s s) = hstar s :=
            fun s hs => by
              dsimp only [h₀]
              rw [if_pos hs]
              ring
          have ht : ν.terminal
              (fun s => h₀ s + Real.log (ν.weight s) - dotM (Grid.last 0 l) (outer s s)) =
              ν.terminal hstar := by
            funext x
            unfold FiniteLaw.terminal
            congr 1
            exact Finset.sum_congr rfl fun s hs => by dsimp only; rw [heq s hs]
          have hf' : ν.field
              (fun s => h₀ s + Real.log (ν.weight s) - dotM (Grid.last 0 l) (outer s s)) =
              ν.field hstar :=
            Finset.sum_congr rfl fun s hs => by dsimp only; rw [heq s hs]
          unfold FiniteLaw.objective
          rw [ht, hf']
        rw [hobj, hval]
    · rintro c ⟨g, _, rfl⟩
      rw [ν.lawObjective_eq l g, hval]
      have hle := hmin (fun s => g s + Real.log (ν.weight s) - dotM (Grid.last 0 l) (outer s s))
      dsimp only [C]
      linarith
  have hstepPhi : ∀ l : Grid k, l.Valid → stepPhi ν.toMeasure l = ψ l.path - C := by
    intro l hl
    have h1 : IsLUB (Set.range fun g : {g : Vec k → ℝ // BoundedBorel g} =>
        lawObjective ν.toMeasure l g.1) (ν.stepValue l - C) := by
      have h2 := (hgreat l hl).isLUB
      convert h2 using 1
      ext c
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨g.1, g.2, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨⟨g, hg⟩, rfl⟩
    haveI : Nonempty {g : Vec k → ℝ // BoundedBorel g} :=
      ⟨⟨fun _ => 0, measurable_const, 0, fun _ => by simp⟩⟩
    rw [(hstep l hl).2]
    exact h1.ciSup_eq
  set f : Path k → ℝ := fun q => phi ν.toMeasure q + C
  have hf_step : ∀ l : Grid k, l.Valid → f l.path = ν.stepValue l := by
    intro l hl
    have hphi_l : phi ν.toMeasure l.path = ψ l.path - C := by
      let u : {l : Grid k // l.Valid} → ℝ := fun l' => normOne (l'.1.path - l.path)
      haveI : (comap u (𝓝 0)).NeBot := by
        refine Filter.NeBot.mono (Filter.pure_neBot (a := (⟨l, hl⟩ : {l : Grid k // l.Valid}))) ?_
        rw [← Filter.map_le_iff_le_comap, Filter.map_pure]
        have h0 : u ⟨l, hl⟩ = 0 := by simp [u, normOne, frob, dotM]
        rw [h0]
        exact pure_le_nhds 0
      refine Tendsto.limUnder_eq ?_
      have hu : Tendsto u (comap u (𝓝 0)) (𝓝 0) := tendsto_comap
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun l' => ?_)
        (by simpa using hu.const_mul (ν.radius ^ 2))
      rw [hstepPhi l'.1 l'.2, Real.norm_eq_abs, sub_sub_sub_cancel_right]
      exact hψlip l.path l'.1.path (Grid.path_Q2 hl).1 (Grid.path_Q2 l'.2).1
    dsimp only [f]
    rw [hphi_l, (hstep l hl).2]
    ring
  have hf_cont : FiniteLaw.L1Continuous f := by
    intro q hq u hQu hu
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hu
    rw [Real.norm_eq_abs]
    have hsub : f (u i) - f q = phi ν.toMeasure (u i) - phi ν.toMeasure q := by
      dsimp only [f]
      ring
    rw [hsub]
    exact hlip (u i) q (hQu i) hq
  have hphi_eq : ∀ q, Q1 q → phi ν.toMeasure q + C = ψ q := huniq f hf_step hf_cont
  have hlam' : lam (Metric.closedBall 0 1)ᶜ = 0 := hlam
  have hsupp_ball : lam.support ⊆ Metric.closedBall 0 1 := by
    first
    | exact Measure.support_subset_of_isClosed Metric.isClosed_closedBall hlam'
    | exact Measure.support_subset_of_isClosed hlam' Metric.isClosed_closedBall
    | exact lam.support_subset_of_isClosed Metric.isClosed_closedBall hlam'
    | exact lam.support_subset_of_isClosed hlam' Metric.isClosed_closedBall
    | exact lam.support_subset_of_isClosed _ Metric.isClosed_closedBall hlam'
    | exact lam.support_subset_of_isClosed _ hlam' Metric.isClosed_closedBall
  have hrad0 : 0 ≤ ν.radius := by
    obtain ⟨s₀, hs₀⟩ := ν.nonempty
    exact le_trans (norm_nonneg s₀) (Finset.le_sup' (fun s => ‖s‖) hs₀)
  have hrad1 : ν.radius ≤ 1 := by
    rw [FiniteLaw.radius, Finset.sup'_le_iff]
    intro s hs
    simpa [Metric.mem_closedBall, dist_zero_right] using hsupp_ball (h s hs)
  have hrad2 : ν.radius ^ 2 ≤ 1 := by nlinarith
  have hrad4 : ν.radius ^ 4 ≤ 1 := by
    have hsq : ν.radius ^ 4 = (ν.radius ^ 2) ^ 2 := by ring
    rw [hsq]
    nlinarith [sq_nonneg ν.radius]
  intro y hy
  refine ⟨p y, (hslop y hy).1, ?_, ?_⟩
  · rw [ν.second_eq]
    exact (hslop y hy).2
  · intro z hz
    have hrem_eq : remainder (phi ν.toMeasure) (p y) y z = remainder ψ (p y) y z := by
      unfold remainder
      have hy' := hphi_eq y hy.1
      have hz' := hphi_eq z hz.1
      linarith
    rw [hrem_eq]
    obtain ⟨hlo, hhi⟩ := hrem y z hy hz
    exact ⟨hlo, le_trans hhi (by nlinarith [sq_nonneg (normTwo (z - y)), hrad4])⟩

end SpinGlass
