-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimPaths

/-! The scalar coefficients as moments of one path and of the pair law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level}

private lemma slope_cont (C : Cited) (hβ : 0 < β) (μ : ProbabilityMeasure Level) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : Continuous (slopeU β μ s) := by
  obtain ⟨hC, -, -⟩ := (C.solutionStability β hβ).1 μ s hs
  have h2 : ContDiff ℝ 2 (Phi β μ s) := contDiff_infty.mp hC 2
  have hd : Differentiable ℝ (slopeU β μ s) :=
    (h2.differentiable_deriv_two : Differentiable ℝ (deriv (Phi β μ s)))
  exact hd.continuous

private lemma brown_own {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (s t : ℝ≥0) :
    ∫ ω, W s ω * W t ω ∂P = min (s : ℝ) t := by
  have hB := hW.toIsPreBrownianReal
  have h := hB.covariance_eval s t
  rw [covariance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two, hB.integral_eval, hB.integral_eval,
    mul_zero, sub_zero] at h
  rw [← NNReal.coe_min, ← h]
  rfl

theorem single_coef (C : Cited) (hβ : 0 < β) {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {W₀ : ℝ≥0 → Ω₀ → ℝ} {X₀ : ℝ → Ω₀ → ℝ} (M : Sph.Model β μ P₀ W₀ X₀)
    {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : I → Bool} (hγ : ∀ a, γ a = false) {r s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {W : I → ℝ≥0 → Ω → ℝ} {X : I → ℝ → Ω → ℝ}
    (h : ScalarPaths P β μ (groupMatrix γ r s) W X) (A : Finset I) :
    ∫ ω, ∏ a ∈ A, slopeU β μ s (X a s ω) ∂P = ∫ ω, slopeU β μ s (X₀ s ω) ^ A.card ∂P₀ := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  have hae : ∀ᵐ ω ∂P, ∀ a, X a s ω = X a₀ s ω := by
    refine ae_all_iff.mpr fun a => ?_
    by_cases ha : a = a₀
    · subst ha; exact Eventually.of_forall fun _ => rfl
    · refine paths_agree C hβ h ha hs.1 hs.2 (le_of_eq ?_)
      rw [groupMatrix, if_neg ha, if_pos (by rw [hγ, hγ])]
  have h1 : ∫ ω, ∏ a ∈ A, slopeU β μ s (X a s ω) ∂P =
      ∫ ω, slopeU β μ s (X a₀ s ω) ^ A.card ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [Finset.prod_congr rfl fun a _ => by rw [hω a], Finset.prod_const]
  have hB := M.brown.toIsPreBrownianReal
  have hfd : ∀ S : Finset (Unit × ℝ≥0), P.map (fun ω (z : S) => W a₀ z.1.2 ω) =
      P₀.map fun ω (z : S) => W₀ z.1.2 ω := fun S =>
    Sph.gauss_same_law (T := Unit × ℝ≥0) (Z := fun z => W a₀ z.2) (Z' := fun z => W₀ z.2)
      (h.driver.gauss.comp_right fun z : Unit × ℝ≥0 => (a₀, z.2))
      (hB.isGaussianProcess.comp_right fun z : Unit × ℝ≥0 => z.2)
      (fun z => h.driver.mean a₀ z.2) (fun z => hB.integral_eval z.2)
      (fun z z' => by rw [h.driver.own, brown_own M.brown]) S
  have hl := Sph.solution_same_law C hβ (I := Unit) (J := Unit) (W := fun _ => W a₀)
    (W' := fun _ => W₀) (fun _ t => h.driver.gauss.aemeasurable (a₀, t))
    (fun _ t => (M.measW t).aemeasurable)
    (fun _ => h.driver.cont.mono fun ω hω => hω a₀) (fun _ => Eventually.of_forall M.contW) hfd
    (X := fun _ => X a₀) (X' := fun _ => X₀) (fun _ => h.solves a₀) (fun _ => M.solves)
    (fun _ => ((), s)) fun _ => hs
  have hc : Continuous fun y : Unit → ℝ => slopeU β μ s (y ()) ^ A.card :=
    ((slope_cont C hβ μ hs).comp (continuous_apply ())).pow _
  have m1 : AEMeasurable (fun ω (_ : Unit) => X a₀ s ω) P :=
    AEMeasurable.of_eval fun _ => (h.solves a₀).1 s
  have m2 : AEMeasurable (fun ω (_ : Unit) => X₀ s ω) P₀ :=
    AEMeasurable.of_eval fun _ => (M.measX s).aemeasurable
  rw [h1]
  calc _ = ∫ y, slopeU β μ s (y ()) ^ A.card ∂P.map fun ω (_ : Unit) => X a₀ s ω :=
        (integral_map m1 hc.aestronglyMeasurable).symm
    _ = ∫ y, slopeU β μ s (y ()) ^ A.card ∂P₀.map fun ω (_ : Unit) => X₀ s ω := by rw [hl]
    _ = _ := integral_map m2 hc.aestronglyMeasurable

theorem pair_coef (C : Cited) (hβ : 0 < β) {Q : ℝ} (hQ : Q ≤ 1) {p : ℝ → Measure (ℝ × ℝ)}
    (hp : IsFieldLaw β μ Q p) {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : I → Bool} {a₀ a₁ : I} (h₀ : γ a₀ = false)
    (h₁ : γ a₁ = true) {r : ℝ} (hr : |r| ≤ Q) {W : I → ℝ≥0 → Ω → ℝ} {X : I → ℝ → Ω → ℝ}
    (h : ScalarPaths P β μ (groupMatrix γ |r| Q) W X) (A : Finset I) :
    ∫ ω, ∏ a ∈ A, groupSign γ r a * Real.tanh (X a Q ω) ∂P =
      ∫ x, Real.tanh x.1 ^ (A.filter fun a => γ a = false).card *
        Real.tanh x.2 ^ (A.filter fun a => γ a = true).card ∂p r := by
  have hne : a₀ ≠ a₁ := fun e => by rw [e, h₁] at h₀; exact Bool.noConfusion h₀
  have hQ0 : 0 ≤ Q := (abs_nonneg r).trans hr
  set e : ℝ := if r < 0 then -1 else 1
  have hagree : ∀ a b, γ a = γ b → X a Q =ᵐ[P] X b Q := fun a b hab => by
    by_cases ha : a = b
    · subst ha; exact Eventually.of_forall fun _ => rfl
    · refine paths_agree C hβ h ha hQ0 hQ (le_of_eq ?_)
      rw [groupMatrix, if_neg ha, if_pos hab]
  have hae : ∀ᵐ ω ∂P, ∀ a, X a Q ω = if γ a = false then X a₀ Q ω else X a₁ Q ω := by
    refine ae_all_iff.mpr fun a => ?_
    by_cases ha : γ a = false
    · simp only [if_pos ha]
      exact hagree a a₀ (by rw [ha, h₀])
    · simp only [if_neg ha]
      exact hagree a a₁ (by rw [h₁]; simpa using ha)
  have hodd : ∀ x, e * Real.tanh x = Real.tanh (e * x) := fun x => by
    simp only [e]
    split_ifs
    · rw [neg_one_mul, neg_one_mul, Real.tanh_neg]
    · rw [one_mul, one_mul]
  have h1 : ∫ ω, ∏ a ∈ A, groupSign γ r a * Real.tanh (X a Q ω) ∂P =
      ∫ ω, Real.tanh (X a₀ Q ω) ^ (A.filter fun a => γ a = false).card *
        Real.tanh (e * X a₁ Q ω) ^ (A.filter fun a => γ a = true).card ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have h2 : ∀ a ∈ A, groupSign γ r a * Real.tanh (X a Q ω) =
        if γ a = false then Real.tanh (X a₀ Q ω) else Real.tanh (e * X a₁ Q ω) := fun a _ => by
      rw [hω a]
      by_cases ha : γ a = false
      · simp [groupSign, ha]
      · have ha' : γ a = true := by simpa using ha
        rw [if_neg ha, if_neg ha, ← hodd]
        simp only [groupSign, ha', true_and, e]
    rw [Finset.prod_congr rfl h2, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    simp only [Bool.not_eq_false]
  let c : Bool → I := fun b => if b then a₁ else a₀
  have hcm : ∀ a b, a ≠ b → groupMatrix γ |r| Q (c a) (c b) = |r| := fun a b hab => by
    cases a <;> cases b
    · exact absurd rfl hab
    · simp only [c, Bool.false_eq_true, if_false, if_true]
      rw [groupMatrix, if_neg hne, if_neg (by rw [h₀, h₁]; exact Bool.false_ne_true)]
    · simp only [c, Bool.false_eq_true, if_false, if_true]
      rw [groupMatrix, if_neg hne.symm, if_neg (by rw [h₀, h₁]; exact Bool.false_ne_true.symm)]
    · exact absurd rfl hab
  have hcne : ∀ a b, a ≠ b → c a ≠ c b := fun a b hab => by
    cases a <;> cases b
    · exact absurd rfl hab
    · exact hne
    · exact hne.symm
    · exact absurd rfl hab
  have hS : ScalarPaths P β μ (fun _ _ => |r|) (fun b => W (c b)) fun b => X (c b) := by
    refine ⟨⟨h.driver.gauss.comp_right fun z : Bool × ℝ≥0 => (c z.1, z.2),
      fun a t => h.driver.mean _ t, fun a s t => h.driver.own _ s t, fun a b hab s t => ?_,
      h.driver.cont.mono fun ω hω a => hω (c a)⟩, fun a => h.solves _⟩
    rw [h.driver.cross _ _ (hcne a b hab), hcm a b hab]
  have hl := hp.2.2 r hr Ω P _ _ hS
  have hm : AEMeasurable (fun ω => (X (c false) Q ω, e * X (c true) Q ω)) P :=
    ((h.solves _).1 Q).prodMk (((h.solves _).1 Q).const_mul e)
  have ht : Continuous Real.tanh := by
    have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [this]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
  have hcont : Continuous fun x : ℝ × ℝ =>
      Real.tanh x.1 ^ (A.filter fun a => γ a = false).card *
        Real.tanh x.2 ^ (A.filter fun a => γ a = true).card :=
    ((ht.comp continuous_fst).pow _).mul ((ht.comp continuous_snd).pow _)
  rw [h1, hl]
  exact (integral_map hm hcont.aestronglyMeasurable).symm

end SpinGlass.Cav
