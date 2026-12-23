-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimPass
public import SpinGlass.Proofs.NetSync

/-! Energy identity, site identity and flip invariance pass to the limit. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}

private theorem rootMean_congr {N : Network} {f f' : Site N → Site N → Noise N → ℝ}
    (h : ∀ o, ∑ u, N.S o u * ∫ g, f o u g ∂noiseLaw N = ∑ u, N.S o u * ∫ g, f' o u g ∂noiseLaw N) :
    rootMean N f = rootMean N f' := congrArg (avg N) (funext h)

private theorem continuous_bounded {F : Arr → ℝ} (hF : Continuous F) : ∃ B, ∀ r, |F r| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨B, fun r => hB r (Set.mem_univ r)⟩

theorem energy_limit (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) {N : ℕ → Network}
    (hN : diffuse N) (h : SpinLimit β N P₁ P₂ Y G') :
    ∫ z, (arrOf z.2 (rowPair 0) : ℝ) ^ 2 ∂sampled (P₁.prod P₂) G' =
      ∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level) := by
  have hF : Continuous fun r : Arr => (r (rowPair 0) : ℝ) ^ 2 :=
    (continuous_subtype_val.comp (continuous_apply _)).pow 2
  have h1 := h _ hF ∅
  simp only [Finset.prod_empty, mul_one] at h1
  refine tendsto_nhds_unique (h1.congr fun m => ?_) (overlap_sync C hβ hμ N hN).1
  unfold rootMean
  refine congrArg (avg (N m)) (funext fun o => ?_)
  rw [← Finset.sum_mul, (N m).row, one_mul]
  rfl

theorem site_limit {N : ℕ → Network} (hc : Cavity β P₁ P₂ G Y G') (h : SpinLimit β N P₁ P₂ Y G')
    {i j : ℕ} (hij : i < j) {F : Arr → ℝ} (hF : Measurable F)
    (hi : Integrable (fun z => F (arrOf z.2)) (sampled (P₁.prod P₂) G')) :
    ∫ z, F (arrOf z.2) * (mag Y z i * mag Y z j) ∂sampled (P₁.prod P₂) G' =
      ∫ z, F (arrOf z.2) * (arrOf z.2 ⟨(i, j), hij⟩ : ℝ) ∂sampled (P₁.prod P₂) G' := by
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) hc.measG'
  let p : Pair := ⟨(i, j), hij⟩
  have harr : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => arrOf z.2 :=
    measurable_arrOf.comp measurable_snd
  have hm := fun a => measurable_mag (Ω₁ := Ω₁) hc.field.meas a
  have hentry : Continuous fun r : Arr => (r p : ℝ) :=
    continuous_subtype_val.comp (continuous_apply p)
  -- continuous test functions
  have hcont : ∀ F : Arr → ℝ, Continuous F →
      ∫ z, F (arrOf z.2) * (mag Y z i * mag Y z j) ∂sampled (P₁.prod P₂) G' =
        ∫ z, F (arrOf z.2) * (arrOf z.2 p : ℝ) ∂sampled (P₁.prod P₂) G' := fun F hF => by
    have h1 := h F hF {i, j}
    have h2 := h (fun r => F r * (r p : ℝ)) (hF.mul hentry) ∅
    simp only [Finset.prod_empty, mul_one, Finset.prod_pair hij.ne] at h1 h2
    refine tendsto_nhds_unique (h1.congr fun m => ?_) h2
    obtain ⟨B, hB⟩ := continuous_bounded hF
    refine rootMean_congr fun o => ?_
    have hfb : ∀ u : Site (N m), boundedBorel fun σ : ℕ → Spin (N m) =>
        F (localArray (N m) o σ) * (signVal (σ i u) * signVal (σ j u)) := fun u => by
      refine ⟨(hF.measurable.comp (measurable_localArray _ o)).mul
        (((measurable_of_countable fun τ : Spin (N m) => signVal (τ u)).comp
          (measurable_pi_apply i)).mul ((measurable_of_countable fun τ : Spin (N m) =>
            signVal (τ u)).comp (measurable_pi_apply j))), B, fun σ => ?_⟩
      rw [abs_mul, abs_mul, abs_signVal, abs_signVal, mul_one, mul_one]
      exact hB _
    have hi1 : ∀ (u : Site (N m)) g, Integrable (fun σ : ℕ → Spin (N m) =>
        F (localArray (N m) o σ) * (signVal (σ i u) * signVal (σ j u)))
          (replicas β (N m) g : Measure (ℕ → Spin (N m))) := fun u g => by
      obtain ⟨B', hB'⟩ := (hfb u).2
      exact Integrable.of_bound (hfb u).1.aestronglyMeasurable B' (Eventually.of_forall hB')
    rw [← Finset.sum_mul, (N m).row, one_mul]
    have e1 : ∑ u, (N m).S o u * ∫ g, ∫ σ, F (localArray (N m) o σ) *
        (signVal (σ i u) * signVal (σ j u)) ∂(replicas β (N m) g : Measure (ℕ → Spin (N m)))
          ∂noiseLaw (N m) = ∫ g, ∑ u, (N m).S o u * ∫ σ, F (localArray (N m) o σ) *
        (signVal (σ i u) * signVal (σ j u)) ∂(replicas β (N m) g : Measure (ℕ → Spin (N m)))
          ∂noiseLaw (N m) := by
      rw [integral_finsetSum _ fun u _ => (integrable_replicas β (N m) (hfb u)).const_mul _]
      exact Finset.sum_congr rfl fun u _ => (integral_const_mul _ _).symm
    refine e1.trans (integral_congr_ae (Eventually.of_forall fun g => ?_))
    have e2 : ∑ u, (N m).S o u * ∫ σ, F (localArray (N m) o σ) *
        (signVal (σ i u) * signVal (σ j u)) ∂(replicas β (N m) g : Measure (ℕ → Spin (N m))) =
          ∫ σ, ∑ u, (N m).S o u * (F (localArray (N m) o σ) *
        (signVal (σ i u) * signVal (σ j u))) ∂(replicas β (N m) g : Measure (ℕ → Spin (N m))) := by
      rw [integral_finsetSum _ fun u _ => (hi1 u g).const_mul _]
      exact Finset.sum_congr rfl fun u _ => (integral_const_mul _ _).symm
    refine e2.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    change _ = F (localArray (N m) o σ) * siteOverlap (N m) o (σ i) (σ j)
    rw [siteOverlap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  -- densities with values between one and three
  let f₁ : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun z => 2 + mag Y z i * mag Y z j
  let f₂ : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun z => 2 + (arrOf z.2 p : ℝ)
  have hf₁m : Measurable f₁ := measurable_const.add ((hm i).mul (hm j))
  have hf₂m : Measurable f₂ := measurable_const.add (hentry.measurable.comp harr)
  have hf₁ : ∀ z, 0 ≤ f₁ z ∧ f₁ z ≤ 3 := fun z => by
    have h1 : |mag Y z i * mag Y z j| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_mag_le z i) (abs_mag_le z j) (abs_nonneg _) zero_le_one).trans
        (one_mul 1).le
    have h2 := abs_le.mp h1
    constructor <;> simp only [f₁] <;> linarith [h2.1, h2.2]
  have hf₂ : ∀ z, 0 ≤ f₂ z ∧ f₂ z ≤ 3 := fun z => by
    obtain ⟨h1, h2⟩ := (arrOf z.2 p).2
    constructor <;> simp only [f₂] <;> linarith
  -- integrals over the two images
  have himg : ∀ f : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ, Measurable f → (∀ z, 0 ≤ f z ∧ f z ≤ 3) →
      IsFiniteMeasure (((sampled (P₁.prod P₂) G').withDensity fun z =>
        ENNReal.ofReal (f z)).map fun z => arrOf z.2) ∧
      ∀ F : Arr → ℝ, Measurable F → ∫ r, F r ∂((sampled (P₁.prod P₂) G').withDensity fun z =>
        ENNReal.ofReal (f z)).map (fun z => arrOf z.2) =
          ∫ z, f z * F (arrOf z.2) ∂sampled (P₁.prod P₂) G' := fun f hf hf3 => by
    have hfin : IsFiniteMeasure ((sampled (P₁.prod P₂) G').withDensity fun z =>
        ENNReal.ofReal (f z)) := by
      refine isFiniteMeasure_withDensity_ofReal ?_
      exact (Integrable.of_bound hf.aestronglyMeasurable 3 (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf3 z).1]; exact (hf3 z).2)).2
    refine ⟨Measure.isFiniteMeasure_map _ _, fun F hF => ?_⟩
    rw [integral_map harr.aemeasurable hF.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
        (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hf3 z).1]
  obtain ⟨hν₁, h₁⟩ := himg f₁ hf₁m hf₁
  obtain ⟨hν₂, h₂⟩ := himg f₂ hf₂m hf₂
  have hbdd : ∀ {F : Arr → ℝ} {f : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ}, Measurable f →
      (∀ z, |f z| ≤ 3) → Integrable (fun z => F (arrOf z.2)) (sampled (P₁.prod P₂) G') →
      Integrable (fun z => F (arrOf z.2) * f z) (sampled (P₁.prod P₂) G') := fun hf hf3 hi =>
    hi.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hf3)
  have hMb : ∀ z : (Ω₁ × Ω₂) × (ℕ → Hil), |mag Y z i * mag Y z j| ≤ 3 := fun z => by
    have h3 := hf₁ z
    rw [abs_le]; constructor <;> simp only [f₁] at h3 <;> linarith [h3.1, h3.2]
  have hRb : ∀ z : (Ω₁ × Ω₂) × (ℕ → Hil), |(arrOf z.2 p : ℝ)| ≤ 3 := fun z => by
    have h3 := hf₂ z
    rw [abs_le]; constructor <;> simp only [f₂] at h3 <;> linarith [h3.1, h3.2]
  have hsplit : ∀ F : Arr → ℝ, Integrable (fun z => F (arrOf z.2)) (sampled (P₁.prod P₂) G') →
      ∫ z, f₁ z * F (arrOf z.2) ∂sampled (P₁.prod P₂) G' =
        2 * ∫ z, F (arrOf z.2) ∂sampled (P₁.prod P₂) G' +
          ∫ z, F (arrOf z.2) * (mag Y z i * mag Y z j) ∂sampled (P₁.prod P₂) G' ∧
      ∫ z, f₂ z * F (arrOf z.2) ∂sampled (P₁.prod P₂) G' =
        2 * ∫ z, F (arrOf z.2) ∂sampled (P₁.prod P₂) G' +
          ∫ z, F (arrOf z.2) * (arrOf z.2 p : ℝ) ∂sampled (P₁.prod P₂) G' := fun F hi => by
    constructor
    · rw [← integral_const_mul, ← integral_add (hi.const_mul 2) (hbdd (f := fun z => mag Y z i * mag Y z j)
        ((hm i).mul (hm j)) hMb hi)]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only [f₁]; ring)
    · rw [← integral_const_mul, ← integral_add (hi.const_mul 2)
        (hbdd (f := fun z => (arrOf z.2 p : ℝ)) (hentry.measurable.comp harr) hRb hi)]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only [f₂]; ring)
  have heq : ((sampled (P₁.prod P₂) G').withDensity fun z => ENNReal.ofReal (f₁ z)).map
      (fun z => arrOf z.2) = ((sampled (P₁.prod P₂) G').withDensity fun z =>
        ENNReal.ofReal (f₂ z)).map fun z => arrOf z.2 := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    have hφi : Integrable (fun z => φ (arrOf z.2)) (sampled (P₁.prod P₂) G') :=
      Integrable.of_bound (φ.continuous.measurable.comp harr).aestronglyMeasurable ‖φ‖
        (Eventually.of_forall fun z => φ.norm_coe_le_norm _)
    rw [h₁ _ φ.continuous.measurable, h₂ _ φ.continuous.measurable, (hsplit _ hφi).1,
      (hsplit _ hφi).2, hcont _ φ.continuous]
  have h3 := h₁ F hF
  rw [heq, h₂ F hF, (hsplit F hi).1, (hsplit F hi).2] at h3
  linarith

/-- The reversal of all spins of the replicas with `ε a = false`. -/
private def turnAll {N : Network} (ε : ℕ → Bool) (σ : ℕ → Spin N) : ℕ → Spin N :=
  fun a x => if ε a then σ a x else !σ a x

private theorem energy_neg (β : ℝ) (N : Network) (g : Noise N) (σ : Spin N) :
    energy β N g (fun x => !σ x) = energy β N g σ := by
  have hs : ∀ b : Bool, signVal (!b) = -signVal b := fun b => by cases b <;> simp [signVal]
  unfold energy
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  split_ifs
  · rw [hs, hs]; ring
  · rfl

private theorem gibbs_neg (β : ℝ) (N : Network) (g : Noise N) (σ : Spin N) :
    gibbs β N g (fun x => !σ x) = gibbs β N g σ := by
  unfold gibbs; rw [energy_neg]

private theorem replicas_turn (β : ℝ) (N : Network) (g : Noise N) (ε : ℕ → Bool) :
    (replicas β N g : Measure (ℕ → Spin N)).map (turnAll ε) = replicas β N g := by
  let e : ℕ → Spin N → Spin N := fun a τ x => if ε a then τ x else !τ x
  have he : ∀ a, (gibbsLaw β N g : Measure (Spin N)).map (e a) = gibbsLaw β N g := fun a => by
    by_cases ha : ε a
    · have : e a = id := by funext τ x; simp [e, ha]
      rw [this, Measure.map_id]
    · have hinv : Function.Involutive (e a) := fun τ => by funext x; simp [e, ha]
      refine Measure.ext_of_singleton fun τ => ?_
      rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ)]
      have h1 : e a ⁻¹' {τ} = {e a τ} := by
        ext τ'; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h => by rw [← h, hinv], fun h => by rw [h, hinv]⟩
      have h2 : ∀ τ, (gibbsLaw β N g : Measure (Spin N)) {τ} = ENNReal.ofReal (gibbs β N g τ) :=
        fun τ => by
          rw [← gibbsLaw_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have h3 : e a τ = fun x => !τ x := by funext x; simp [e, ha]
      rw [h1, h2, h2, h3, gibbs_neg]
  change (Measure.infinitePi fun _ : ℕ => (gibbsLaw β N g : Measure (Spin N))).map
    (fun σ a => e a (σ a)) = Measure.infinitePi fun _ : ℕ => (gibbsLaw β N g : Measure (Spin N))
  rw [Measure.infinitePi_map_pi _ fun a => measurable_of_finite (e a)]
  simp only [he]

private theorem local_turn (N : Network) (o : Site N) (ε : ℕ → Bool) (σ : ℕ → Spin N) :
    localArray N o (turnAll ε σ) = signFlip ε (localArray N o σ) := by
  refine funext fun p => Subtype.ext ?_
  change siteOverlap N o (turnAll ε σ p.1.1) (turnAll ε σ p.1.2) =
    signVal (ε p.1.1) * signVal (ε p.1.2) * siteOverlap N o (σ p.1.1) (σ p.1.2)
  unfold siteOverlap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : ∀ a, signVal (turnAll ε σ a y) = signVal (ε a) * signVal (σ a y) := fun a => by
    unfold turnAll
    cases ε a <;> cases σ a y <;> simp [signVal]
  rw [h, h]; ring

theorem flip_limit {N : ℕ → Network} (hc : Cavity β P₁ P₂ G Y G') (h : SpinLimit β N P₁ P₂ Y G')
    (ε : ℕ → Bool) : (sampled (P₁.prod P₂) G').map (fun z => signFlip ε (arrOf z.2)) =
      (sampled (P₁.prod P₂) G').map fun z => arrOf z.2 := by
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) hc.measG'
  have harr : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => arrOf z.2 :=
    measurable_arrOf.comp measurable_snd
  have hsc : Continuous (signFlip ε) := continuous_pi fun p =>
    Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp (continuous_apply p))) _
  have hs : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => signFlip ε (arrOf z.2) :=
    hsc.measurable.comp harr
  have hf1 : IsFiniteMeasure ((sampled (P₁.prod P₂) G').map fun z => signFlip ε (arrOf z.2)) :=
    Measure.isFiniteMeasure_map _ _
  have hf2 : IsFiniteMeasure ((sampled (P₁.prod P₂) G').map fun z => arrOf z.2) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  rw [integral_map hs.aemeasurable φ.continuous.measurable.aestronglyMeasurable,
    integral_map harr.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  have h1 := h _ (φ.continuous.comp hsc) ∅
  have h2 := h _ φ.continuous ∅
  simp only [Finset.prod_empty, mul_one, Function.comp_apply] at h1 h2
  refine tendsto_nhds_unique (h1.congr fun m => ?_) h2
  unfold rootMean
  refine congrArg (avg (N m)) (funext fun o => Finset.sum_congr rfl fun u _ => ?_)
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun g => ?_))
  simp only [← local_turn]
  have ht : Measurable (turnAll (N := N m) ε) := Measurable.of_eval fun a =>
    (measurable_of_finite fun τ : Spin (N m) => fun x => if ε a then τ x else !τ x).comp
      (measurable_pi_apply a)
  have hφ : Measurable fun σ : ℕ → Spin (N m) => φ (localArray (N m) o σ) :=
    φ.continuous.measurable.comp (measurable_localArray _ o)
  conv_rhs => rw [← replicas_turn β (N m) g ε]
  exact (integral_map ht.aemeasurable hφ.aestronglyMeasurable).symm

end SpinGlass.Cav
