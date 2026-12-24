-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimPass
public import SpinGlass.Proofs.LimCyl
public import SpinGlass.Proofs.NetSync

/-! The local spin moments pass to the limit, conditionally on the whole array. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}

section cut
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A continuous cutoff which is positive exactly where all constraints hold. -/
private def cut (ι : I ↪ ℕ) (D : I → I → ℝ) (η : ℝ) (x : Arr) : ℝ :=
  ∏ p : I × I, if p.1 = p.2 then 1 else max 0 (η - |entry x (ι p.1) (ι p.2) - D p.1 p.2|)

private theorem continuous_cut (ι : I ↪ ℕ) (D : I → I → ℝ) (η : ℝ) : Continuous (cut ι D η) := by
  refine continuous_finsetProd _ fun p _ => ?_
  split_ifs
  · exact continuous_const
  · exact continuous_const.max (continuous_const.sub
      (continuous_abs.comp ((continuous_entry _ _).sub continuous_const)))

private theorem cut_nonneg (ι : I ↪ ℕ) (D : I → I → ℝ) (η : ℝ) (x : Arr) : 0 ≤ cut ι D η x :=
  Finset.prod_nonneg fun p _ => by split_ifs; exacts [zero_le_one, le_max_left _ _]

private theorem cut_ne_zero {ι : I ↪ ℕ} {D : I → I → ℝ} {η : ℝ} {x : Arr} : cut ι D η x ≠ 0 ↔
    ∀ a b, a ≠ b → |entry x (ι a) (ι b) - D a b| < η := by
  unfold cut
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h a b hab
    have h1 := h (a, b) (Finset.mem_univ _)
    simp only [hab, ite_false] at h1
    by_contra hcon
    exact h1 (max_eq_left (by linarith [not_lt.mp hcon]))
  · intro h p _
    split_ifs with hp
    · exact one_ne_zero
    · have h1 := h p.1 p.2 hp
      exact (lt_max_of_lt_right (by linarith)).ne'

end cut

private theorem bounded_of_continuous {F : Arr → ℝ} (hF : Continuous F) :
    ∃ B, 0 ≤ B ∧ ∀ r, |F r| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun r => (hB r (Set.mem_univ r)).trans (le_max_left _ _)⟩

private theorem abs_signMoment_le {Ω I : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : I → ℝ → Ω → ℝ) (γ : I → Bool) (r : ℝ) (A : Finset I) :
    |signMoment P X γ r A| ≤ 1 := by
  unfold signMoment
  have h := norm_integral_le_of_norm_le_const (μ := P)
    (f := fun ω => ∏ a ∈ A, groupSign γ r a * Real.tanh (X a 1 ω)) (C := 1)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => ?_
      have h1 : |groupSign γ r a| = 1 := by unfold groupSign; split_ifs <;> simp
      rw [abs_mul, h1, one_mul]
      exact (Real.abs_tanh_lt_one _).le)
  rwa [probReal_univ, mul_one] at h

section step
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The event of the local moments. -/
private def badEv (N : Network) (D : I → I → ℝ) (d ε η : ℝ) (A : Finset I) (o : Site N) :
    Set (I → Spin N) :=
  {σ | (∀ a b, a ≠ b → |siteOverlap N o (σ a) (σ b) - D a b| < η) ∧
    ε < |act N.S (fun x => ∏ a ∈ A, signVal (σ a x)) o - d|}

/-- One network: the spins at the neighbor against the constant `d`. -/
private theorem step_one (β : ℝ) (N : Network) (D : I → I → ℝ) {d ε η : ℝ} (hd : |d| ≤ 1)
    (hε : 0 < ε) (A : Finset I) (ι : I ↪ ℕ) {T : Arr → ℝ} (hT : Continuous T) (h0 : ∀ r, 0 ≤ T r)
    {t : ℝ} (ht : ∀ r, |T r * cut ι D η r| ≤ t) :
    |rootMean N (fun o u g => ∫ σ, (T (localArray N o σ) * cut ι D η (localArray N o σ)) *
        ∏ a ∈ A.map ι, signVal (σ a u) ∂(replicas β N g : Measure (ℕ → Spin N))) -
      d * rootMean N fun o _ g => ∫ σ, T (localArray N o σ) * cut ι D η (localArray N o σ)
        ∂(replicas β N g : Measure (ℕ → Spin N))| ≤
    ε * rootMean N (fun o _ g => ∫ σ, T (localArray N o σ) * cut ι D η (localArray N o σ)
        ∂(replicas β N g : Measure (ℕ → Spin N))) +
      2 * t * avg N fun o => ∫ g, (Measure.pi fun _ : I => (gibbsLaw β N g : Measure (Spin N))).real
        (badEv N D d ε η A o) ∂noiseLaw N := by
  let F : Site N → (ℕ → Spin N) → ℝ := fun o σ =>
    T (localArray N o σ) * cut ι D η (localArray N o σ)
  let V : Site N → (ℕ → Spin N) → ℝ := fun o σ =>
    act N.S (fun x => ∏ a ∈ A, signVal (σ (ι a) x)) o
  have hF0 : ∀ o σ, 0 ≤ F o σ := fun o σ => mul_nonneg (h0 _) (cut_nonneg ι D η _)
  have hFt : ∀ o σ, |F o σ| ≤ t := fun o σ => ht _
  have hFm : ∀ o, Measurable (F o) := fun o =>
    (hT.mul (continuous_cut ι D η)).measurable.comp (measurable_localArray N o)
  have hsp : ∀ (a : ℕ) (u : Site N), Measurable fun σ : ℕ → Spin N => signVal (σ a u) :=
    fun a u => (measurable_of_countable fun τ : Spin N => signVal (τ u)).comp (measurable_pi_apply a)
  have hpm : ∀ u, Measurable fun σ : ℕ → Spin N => ∏ a ∈ A, signVal (σ (ι a) u) := fun u =>
    Finset.measurable_prod _ fun a _ => hsp _ u
  have hp1 : ∀ (σ : ℕ → Spin N) u, |∏ a ∈ A, signVal (σ (ι a) u)| ≤ 1 := fun σ u => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => (abs_signVal _).le
  have hVm : ∀ o, Measurable (V o) := fun o =>
    Finset.measurable_sum _ fun u _ => measurable_const.mul (hpm u)
  have hV1 : ∀ o σ, |V o σ| ≤ 1 := fun o σ => abs_act_le N.isKernel (hp1 σ) o
  have hFV : ∀ o, boundedBorel fun σ => F o σ * (V o σ - d) := fun o =>
    ⟨(hFm o).mul ((hVm o).sub_const d), t * 2, fun σ => by
      rw [abs_mul]
      refine mul_le_mul (hFt o σ) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hFt o σ))
      have := abs_sub (V o σ) d
      linarith [hV1 o σ]⟩
  have hFu : ∀ o u, boundedBorel fun σ => F o σ * ∏ a ∈ A, signVal (σ (ι a) u) := fun o u =>
    ⟨(hFm o).mul (hpm u), t * 1, fun σ => by
      rw [abs_mul]
      exact mul_le_mul (hFt o σ) (hp1 σ u) (abs_nonneg _) ((abs_nonneg _).trans (hFt o σ))⟩
  have hFb : ∀ o, boundedBorel (F o) := fun o => ⟨hFm o, t, hFt o⟩
  have hint : ∀ {f : (ℕ → Spin N) → ℝ}, boundedBorel f → ∀ g,
      Integrable f (replicas β N g : Measure (ℕ → Spin N)) := fun hf g =>
    Integrable.of_bound hf.1.aestronglyMeasurable hf.2.choose
      (Eventually.of_forall hf.2.choose_spec)
  -- the mean over the neighbor
  have h1 : ∀ o, ∑ u, N.S o u * ∫ g, ∫ σ, F o σ * ∏ a ∈ A.map ι, signVal (σ a u)
      ∂(replicas β N g : Measure (ℕ → Spin N)) ∂noiseLaw N - d * ∫ g, ∫ σ, F o σ
        ∂(replicas β N g : Measure (ℕ → Spin N)) ∂noiseLaw N =
      ∫ g, ∫ σ, F o σ * (V o σ - d) ∂(replicas β N g : Measure (ℕ → Spin N)) ∂noiseLaw N := fun o => by
    simp only [Finset.prod_map]
    have e1 : ∑ u, N.S o u * ∫ g, ∫ σ, F o σ * ∏ a ∈ A, signVal (σ (ι a) u)
        ∂(replicas β N g : Measure (ℕ → Spin N)) ∂noiseLaw N =
        ∫ g, ∑ u, N.S o u * ∫ σ, F o σ * ∏ a ∈ A, signVal (σ (ι a) u)
          ∂(replicas β N g : Measure (ℕ → Spin N)) ∂noiseLaw N := by
      rw [integral_finsetSum _ fun u _ => (integrable_replicas β N (hFu o u)).const_mul _]
      exact Finset.sum_congr rfl fun u _ => (integral_const_mul _ _).symm
    rw [e1, ← integral_const_mul, ← integral_sub (integrable_finsetSum _ fun u _ =>
      (integrable_replicas β N (hFu o u)).const_mul _) ((integrable_replicas β N (hFb o)).const_mul d)]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    beta_reduce
    have e2 : ∑ u, N.S o u * ∫ σ, F o σ * ∏ a ∈ A, signVal (σ (ι a) u)
        ∂(replicas β N g : Measure (ℕ → Spin N)) = ∫ σ, F o σ * V o σ
          ∂(replicas β N g : Measure (ℕ → Spin N)) := by
      have e3 : ∑ u, N.S o u * ∫ σ, F o σ * ∏ a ∈ A, signVal (σ (ι a) u)
          ∂(replicas β N g : Measure (ℕ → Spin N)) = ∫ σ, ∑ u, N.S o u *
            (F o σ * ∏ a ∈ A, signVal (σ (ι a) u)) ∂(replicas β N g : Measure (ℕ → Spin N)) := by
        rw [integral_finsetSum _ fun u _ => (hint (hFu o u) g).const_mul _]
        exact Finset.sum_congr rfl fun u _ => (integral_const_mul _ _).symm
      refine e3.trans (integral_congr_ae (Eventually.of_forall fun σ => ?_))
      simp only [V, act, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    have hFVb : boundedBorel fun σ => F o σ * V o σ := ⟨(hFm o).mul (hVm o), t * 1, fun σ => by
      rw [abs_mul]
      exact mul_le_mul (hFt o σ) (hV1 o σ) (abs_nonneg _) ((abs_nonneg _).trans (hFt o σ))⟩
    rw [e2, ← integral_const_mul, ← integral_sub (hint hFVb g) ((hint (hFb o) g).const_mul d)]
    exact integral_congr_ae (Eventually.of_forall fun σ => by ring)
  -- the bound at one root
  have h2 : ∀ o, |∫ g, ∫ σ, F o σ * (V o σ - d) ∂(replicas β N g : Measure (ℕ → Spin N))
      ∂noiseLaw N| ≤ ε * ∫ g, ∫ σ, F o σ ∂(replicas β N g : Measure (ℕ → Spin N)) ∂noiseLaw N +
        2 * t * ∫ g, (Measure.pi fun _ : I => (gibbsLaw β N g : Measure (Spin N))).real
          (badEv N D d ε η A o) ∂noiseLaw N := fun o => by
    let b : (I → Spin N) → ℝ := (badEv N D d ε η A o).indicator fun _ => 1
    have hbm : boundedBorel fun σ : ℕ → Spin N => b fun a => σ (ι a) :=
      ⟨(measurable_of_finite b).comp (Measurable.of_eval fun a => measurable_pi_apply _), 1,
        fun σ => by simp only [b, Set.indicator]; split_ifs <;> simp⟩
    have hpr : ∀ g, (Measure.pi fun _ : I => (gibbsLaw β N g : Measure (Spin N))).real
        (badEv N D d ε η A o) = ∫ σ, b (fun a => σ (ι a))
          ∂(replicas β N g : Measure (ℕ → Spin N)) := fun g => by
      rw [pi_gibbs_real, replicas_mean β N g ι b]
    have hpt : ∀ σ, |F o σ * (V o σ - d)| ≤ ε * F o σ + 2 * t * b fun a => σ (ι a) := fun σ => by
      have ht0 : 0 ≤ t := (abs_nonneg _).trans (hFt o σ)
      rw [abs_mul, abs_of_nonneg (hF0 o σ)]
      by_cases hz : F o σ = 0
      · rw [hz, zero_mul, mul_zero, zero_add]
        have : 0 ≤ b fun a => σ (ι a) := Set.indicator_nonneg (fun _ _ => zero_le_one) _
        positivity
      · have hcut : cut ι D η (localArray N o σ) ≠ 0 := fun h => hz (by simp only [F, h, mul_zero])
        have hcon := cut_ne_zero.mp hcut
        simp only [entry_local] at hcon
        by_cases hV : ε < |V o σ - d|
        · have hmem : (fun a => σ (ι a)) ∈ badEv N D d ε η A o := by
            rw [badEv, Set.mem_ofPred_eq]; exact ⟨hcon, hV⟩
          have hb1 : b (fun a => σ (ι a)) = 1 := Set.indicator_of_mem hmem _
          rw [hb1, mul_one]
          have h3 := abs_sub (V o σ) d
          have h4 : F o σ ≤ t := (le_abs_self _).trans (hFt o σ)
          have h5 : F o σ * |V o σ - d| ≤ t * 2 :=
            mul_le_mul h4 (by linarith [hV1 o σ]) (abs_nonneg _) ht0
          have h6 := mul_nonneg hε.le (hF0 o σ)
          linarith
        · have h3 : 0 ≤ b fun a => σ (ι a) := Set.indicator_nonneg (fun _ _ => zero_le_one) _
          have h4 := mul_le_mul_of_nonneg_left (not_lt.mp hV) (hF0 o σ)
          have h5 : 0 ≤ 2 * t * b fun a => σ (ι a) := by positivity
          linarith
    simp only [hpr]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrable_replicas β N (hFb o)).const_mul ε) ((integrable_replicas β N hbm).const_mul _)]
    refine abs_integral_le_integral_abs.trans (integral_mono (integrable_replicas β N (hFV o)).abs
      (((integrable_replicas β N (hFb o)).const_mul ε).add
        ((integrable_replicas β N hbm).const_mul _)) fun g => ?_)
    beta_reduce
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hint (hFb o) g).const_mul ε)
      ((hint hbm g).const_mul _)]
    exact abs_integral_le_integral_abs.trans (integral_mono (hint (hFV o) g).abs
      (((hint (hFb o) g).const_mul ε).add ((hint hbm g).const_mul _)) hpt)
  -- the mean over the root
  have h3 : ∀ f : Site N → Noise N → ℝ, rootMean N (fun o _ g => f o g) =
      avg N fun o => ∫ g, f o g ∂noiseLaw N := fun f => by
    unfold rootMean
    refine congrArg (avg N) (funext fun o => ?_)
    rw [← Finset.sum_mul, N.row, one_mul]
  rw [h3, ← avg_mul, ← avg_mul, ← avg_mul]
  unfold rootMean
  rw [← avg_sub, ← avg_add]
  refine (abs_avg_le N _).trans (avg_mono N fun o => ?_)
  rw [h1 o]
  exact h2 o

end step

theorem moment_limit (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) {N : ℕ → Network}
    (hN : diffuse N) (hc : Cavity β P₁ P₂ G Y G') (h : SpinLimit β N P₁ P₂ Y G')
    {I : Type} [Fintype I] [DecidableEq I] (γ : I → Bool) {k : ℕ} (hγ : Groups γ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ A : Finset I, A.Nonempty → ∀ r s : ℝ, |r| ≤ s → s ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : I → ℝ≥0 → Ω → ℝ) (X : I → ℝ → Ω → ℝ),
      ScalarPaths P β μ (groupMatrix γ |r| s) W X →
    ∀ (ι : I ↪ ℕ) (F : Arr → ℝ), Measurable F → (∀ x, 0 ≤ F x) →
      Integrable (fun z => F (arrOf z.2)) (sampled (P₁.prod P₂) G') →
      (∀ x, F x ≠ 0 → ∀ a b, a ≠ b → |entry x (ι a) (ι b) - groupMatrix γ r s a b| < η) →
      |∫ z, F (arrOf z.2) * (∏ a ∈ A, mag Y z (ι a) - signMoment P X γ r A)
          ∂sampled (P₁.prod P₂) G'| ≤ ε * ∫ z, F (arrOf z.2) ∂sampled (P₁.prod P₂) G' := by
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) hc.measG'
  obtain ⟨η, hη, hloc⟩ := local_moments C hβ hμ γ hγ hε
  refine ⟨η, hη, fun A hA r s hr hs Ω _ P _ W X hX ι F hF hF0 hFi hsupp => ?_⟩
  have hbad := hloc η hη le_rfl A hA r s hr hs Ω P W X hX N hN
  set d := signMoment P X γ r A with hd
  have hd1 : |d| ≤ 1 := abs_signMoment_le X γ r A
  set D := groupMatrix γ r s
  let χ := cut ι D η
  have hχ : Continuous χ := continuous_cut ι D η
  have hχ0 : ∀ x, 0 ≤ χ x := cut_nonneg ι D η
  set S := sampled (P₁.prod P₂) G'
  let Z : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun z => ∏ a ∈ A, mag Y z (ι a)
  have harr : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => arrOf z.2 :=
    measurable_arrOf.comp measurable_snd
  have hZm : Measurable Z := Finset.measurable_prod _ fun a _ => measurable_mag hc.field.meas _
  have hZ1 : ∀ z, |Z z| ≤ 1 := fun z => by
    simp only [Z]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => abs_mag_le z _
  -- continuous test functions
  have hcont : ∀ T : Arr → ℝ, Continuous T → (∀ x, 0 ≤ T x) →
      |∫ z, T (arrOf z.2) * χ (arrOf z.2) * Z z ∂S - d * ∫ z, T (arrOf z.2) * χ (arrOf z.2) ∂S| ≤
        ε * ∫ z, T (arrOf z.2) * χ (arrOf z.2) ∂S := fun T hT hT0 => by
    obtain ⟨t, -, ht⟩ := bounded_of_continuous (hT.mul hχ)
    have h1 := h _ (hT.mul hχ) (A.map ι)
    have h2 := h _ (hT.mul hχ) ∅
    simp only [Finset.prod_empty, mul_one, Finset.prod_map] at h1 h2
    have h3 := (h1.sub (h2.const_mul d)).abs
    have h4 := (h2.const_mul ε).add (hbad.const_mul (2 * t))
    rw [mul_zero, add_zero] at h4
    refine le_of_tendsto_of_tendsto' h3 h4 fun m => ?_
    have h5 := step_one β (N m) D hd1 hε A ι hT hT0 (t := t) (η := η) fun x => ht x
    simp only [Finset.prod_map] at h5
    exact h5
  -- images with a density
  obtain ⟨c, hc0, hcχ⟩ := bounded_of_continuous hχ
  have himg : ∀ f : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ, Measurable f → (∀ z, 0 ≤ f z ∧ f z ≤ ε + 4) →
      IsFiniteMeasure ((S.withDensity fun z => ENNReal.ofReal (χ (arrOf z.2) * f z)).map
        fun z => arrOf z.2) ∧
      (∀ T : Arr → ℝ, Measurable T → ∫ x, T x ∂(S.withDensity fun z =>
          ENNReal.ofReal (χ (arrOf z.2) * f z)).map (fun z => arrOf z.2) =
          ∫ z, T (arrOf z.2) * χ (arrOf z.2) * f z ∂S) ∧
      ∀ T : Arr → ℝ, Measurable T → (∀ x, 0 ≤ T x) →
        ∫⁻ x, ENNReal.ofReal (T x) ∂(S.withDensity fun z =>
          ENNReal.ofReal (χ (arrOf z.2) * f z)).map (fun z => arrOf z.2) =
          ∫⁻ z, ENNReal.ofReal (T (arrOf z.2) * χ (arrOf z.2) * f z) ∂S := fun f hf hf3 => by
    have hdm : Measurable fun z => χ (arrOf z.2) * f z := (hχ.measurable.comp harr).mul hf
    have hd0 : ∀ z, 0 ≤ χ (arrOf z.2) * f z := fun z => mul_nonneg (hχ0 _) (hf3 z).1
    have hfin : IsFiniteMeasure (S.withDensity fun z => ENNReal.ofReal (χ (arrOf z.2) * f z)) := by
      refine isFiniteMeasure_withDensity_ofReal ?_
      refine (Integrable.of_bound hdm.aestronglyMeasurable (c * (ε + 4))
        (Eventually.of_forall fun z => ?_)).2
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hcχ _) (by rw [abs_of_nonneg (hf3 z).1]; exact (hf3 z).2) (abs_nonneg _) hc0
    refine ⟨Measure.isFiniteMeasure_map _ _, fun T hT => ?_, fun T hT hT0 => ?_⟩
    · rw [integral_map harr.aemeasurable hT.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hdm.ennreal_ofReal
          (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hd0 z)]
      ring
    · have hTm : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => ENNReal.ofReal (T (arrOf z.2)) :=
        (hT.comp harr).ennreal_ofReal
      rw [lintegral_map hT.ennreal_ofReal harr,
        lintegral_withDensity_eq_lintegral_mul _ hdm.ennreal_ofReal hTm]
      refine lintegral_congr fun z => ?_
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hd0 z)]
      congr 1
      ring
  -- both signs at once
  have hmain : ∀ e : ℝ, |e| = 1 → ∫ z, F (arrOf z.2) * (e * (Z z - d)) ∂S ≤
      ε * ∫ z, F (arrOf z.2) ∂S := fun e he => by
    let f₁ : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun z => e * (Z z - d) + 2
    let f₂ : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun _ => ε + 2
    have hgm : Measurable fun z => e * (Z z - d) := measurable_const.mul (hZm.sub_const d)
    have hg2 : ∀ z, |e * (Z z - d)| ≤ 2 := fun z => by
      rw [abs_mul, he, one_mul]
      have := abs_sub (Z z) d
      linarith [hZ1 z]
    have hf₁ : ∀ z, 0 ≤ f₁ z ∧ f₁ z ≤ ε + 4 := fun z => by
      have h2 := abs_le.mp (hg2 z)
      constructor <;> simp only [f₁] <;> linarith [h2.1, h2.2]
    obtain ⟨hν₁, hr₁, hl₁⟩ := himg f₁ (hgm.add_const 2) hf₁
    obtain ⟨hν₂, hr₂, hl₂⟩ := himg f₂ measurable_const fun z => ⟨by positivity, by
      simp only [f₂]; linarith⟩
    have hle := le_of_continuous (ν₁ := (S.withDensity fun z =>
      ENNReal.ofReal (χ (arrOf z.2) * f₁ z)).map fun z => arrOf z.2) (ν₂ := (S.withDensity fun z =>
      ENNReal.ofReal (χ (arrOf z.2) * f₂ z)).map fun z => arrOf z.2) fun T hT hT0 => by
        rw [hr₁ T hT.measurable, hr₂ T hT.measurable]
        obtain ⟨t, -, ht⟩ := bounded_of_continuous (hT.mul hχ)
        have hTi : Integrable (fun z => T (arrOf z.2) * χ (arrOf z.2)) S :=
          Integrable.of_bound ((hT.mul hχ).measurable.comp harr).aestronglyMeasurable t
            (Eventually.of_forall fun z => ht _)
        have hTg : Integrable (fun z => T (arrOf z.2) * χ (arrOf z.2) * (e * (Z z - d))) S :=
          hTi.mul_bdd hgm.aestronglyMeasurable (Eventually.of_forall hg2)
        have hTZ : Integrable (fun z => T (arrOf z.2) * χ (arrOf z.2) * Z z) S :=
          hTi.mul_bdd hZm.aestronglyMeasurable (Eventually.of_forall hZ1)
        have hTd : Integrable (fun z => e * (T (arrOf z.2) * χ (arrOf z.2) * Z z -
            d * (T (arrOf z.2) * χ (arrOf z.2)))) S := (hTZ.sub (hTi.const_mul d)).const_mul e
        have e1 : ∫ z, T (arrOf z.2) * χ (arrOf z.2) * f₁ z ∂S =
            e * (∫ z, T (arrOf z.2) * χ (arrOf z.2) * Z z ∂S -
              d * ∫ z, T (arrOf z.2) * χ (arrOf z.2) ∂S) +
                2 * ∫ z, T (arrOf z.2) * χ (arrOf z.2) ∂S := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hTZ (hTi.const_mul d),
            ← integral_const_mul, ← integral_add hTd (hTi.const_mul 2)]
          exact integral_congr_ae (Eventually.of_forall fun z => by simp only [f₁]; ring)
        have e2 : ∫ z, T (arrOf z.2) * χ (arrOf z.2) * f₂ z ∂S =
            (ε + 2) * ∫ z, T (arrOf z.2) * χ (arrOf z.2) ∂S := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun z => by simp only [f₂]; ring)
        rw [e1, e2]
        have h3 := hcont T hT hT0
        have h4 := (le_abs_self (e * (∫ z, T (arrOf z.2) * χ (arrOf z.2) * Z z ∂S -
          d * ∫ z, T (arrOf z.2) * χ (arrOf z.2) ∂S)))
        rw [abs_mul, he, one_mul] at h4
        linarith
    -- apply the order of the measures to the quotient
    let F' : Arr → ℝ := fun x => F x / χ x
    have hF'm : Measurable F' := hF.div hχ.measurable
    have hF'0 : ∀ x, 0 ≤ F' x := fun x => div_nonneg (hF0 x) (hχ0 x)
    have hF'χ : ∀ x, F' x * χ x = F x := fun x => by
      by_cases hx : F x = 0
      · simp [F', hx]
      · exact div_mul_cancel₀ _ (cut_ne_zero.mpr (hsupp x hx))
    have h5 := lintegral_mono' hle (le_refl fun x => ENNReal.ofReal (F' x))
    rw [hl₁ F' hF'm hF'0, hl₂ F' hF'm hF'0] at h5
    simp only [hF'χ] at h5
    have hFg : Integrable (fun z => F (arrOf z.2) * (e * (Z z - d))) S :=
      hFi.mul_bdd hgm.aestronglyMeasurable (Eventually.of_forall hg2)
    have hi₁ : Integrable (fun z => F (arrOf z.2) * f₁ z) S := by
      refine (hFg.add (hFi.mul_const 2)).congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.add_apply, f₁]; ring
    have hi₂ : Integrable (fun z => F (arrOf z.2) * f₂ z) S := hFi.mul_const _
    have h02 : ∀ z, 0 ≤ F (arrOf z.2) * f₂ z := fun z =>
      mul_nonneg (hF0 _) (by simp only [f₂]; positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hi₁
        (Eventually.of_forall fun z => mul_nonneg (hF0 _) (hf₁ z).1),
      ← ofReal_integral_eq_lintegral_ofReal hi₂ (Eventually.of_forall h02),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg h02)] at h5
    have e3 : ∫ z, F (arrOf z.2) * f₁ z ∂S = ∫ z, F (arrOf z.2) * (e * (Z z - d)) ∂S +
        2 * ∫ z, F (arrOf z.2) ∂S := by
      rw [← integral_const_mul, ← integral_add hFg (hFi.const_mul 2)]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only [f₁]; ring)
    have e4 : ∫ z, F (arrOf z.2) * f₂ z ∂S = (ε + 2) * ∫ z, F (arrOf z.2) ∂S := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only [f₂]; ring)
    rw [e3, e4] at h5
    linarith
  have h1 := hmain 1 abs_one
  have h2 := hmain (-1) (by simp)
  rw [abs_le]
  constructor
  · have h3 : ∫ z, F (arrOf z.2) * (-1 * (Z z - d)) ∂S = -∫ z, F (arrOf z.2) * (Z z - d) ∂S := by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [h3] at h2
    linarith
  · simpa using h1

end SpinGlass.Cav
