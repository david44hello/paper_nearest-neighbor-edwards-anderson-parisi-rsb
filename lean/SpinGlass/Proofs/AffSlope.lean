module

public import SpinGlass.Proofs.AffFresh
public import SpinGlass.Proofs.AffExpand

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology

namespace SpinGlass.Aff

variable (c : FiniteLevels) {k : ℕ} [NeZero k]

theorem treeCov_abs_le {δ : ℕ → Mat k} (hδ : ∀ m, (δ m).PosSemidef) {V : ℝ}
    (hV : ∀ i, tot δ c.r i i ≤ V) (s t : Joint c k) : |treeCov c δ s t| ≤ V := by
  classical
  have hg := field_gauss c hδ
  have hdiag (u : Joint c k) : treeCov c δ u u ≤ V := by
    simpa only [treeCov, meet_self] using hV u.2
  by_cases hst : s = t
  · subst t
    have hp := hg.psd {s} (fun _ => (1 : ℝ))
    simp only [Finset.sum_singleton, one_mul] at hp
    rw [abs_of_nonneg hp]
    exact hdiag s
  · have hp := hg.psd {s, t} (fun _ => (1 : ℝ))
    have hm := hg.psd {s, t} (fun u => if u = s then (1 : ℝ) else -1)
    simp [Finset.sum_insert, hst, Ne.symm hst] at hp hm
    have hs := hdiag s
    have ht := hdiag t
    have hsym := hg.symm s t
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma samples_abs_le_aux {S : Type} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsProbabilityMeasure μ]
    {l : ℕ} {f : (Fin l → S) → ℝ} {K : ℝ} (hf : ∀ s, |f s| ≤ K) :
    |samples μ l f| ≤ K := by
  have hfi : Integrable f (Measure.pi fun _ : Fin l => μ) := by
    refine (integrable_const K).mono'
      (measurable_of_countable f).aestronglyMeasurable ?_
    exact Eventually.of_forall fun s => by
      simpa only [Real.norm_eq_abs] using hf s
  calc
    |samples μ l f| ≤ ∫ s, |f s| ∂(Measure.pi fun _ : Fin l => μ) := by
      simpa only [samples, Real.norm_eq_abs] using
        (norm_integral_le_integral_norm f (μ := Measure.pi fun _ : Fin l => μ))
    _ ≤ ∫ _s : Fin l → S, K ∂(Measure.pi fun _ : Fin l => μ) :=
      integral_mono hfi.abs (integrable_const _) hf
    _ = K := by simp

private lemma finite_iid_law_measurable_aux {X S : Type}
    [MeasurableSpace X] [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S]
    (p : X → ProbabilityMeasure S) (hp : Measurable p) (l : ℕ) :
    Measurable (fun x => Measure.pi fun _ : Fin l => (p x : Measure S)) := by
  classical
  first
  | solve | fun_prop
  | solve | measurability
  | have hcoe : Measurable (fun x => (p x : Measure S)) := by
      first
      | exact measurable_subtype_coe.comp hp
      | exact ProbabilityMeasure.measurable_toMeasure.comp hp
      | fun_prop
      | measurability
    have hpoint (s : S) :
        Measurable (fun x => (p x : Measure S) {s}) :=
      (Measure.measurable_coe (measurableSet_singleton s)).comp hcoe
    have hsingle (s : Fin l → S) :
        Measurable (fun x =>
          (Measure.pi fun _ : Fin l => (p x : Measure S)) {s}) := by
      simp only [Measure.pi_singleton]
      first
      | exact Finset.measurable_prod _ (fun i _ => hpoint (s i))
      | fun_prop
      | measurability
    have heval (t : Set (Fin l → S)) (ht : MeasurableSet t) :
        Measurable (fun x =>
          (Measure.pi fun _ : Fin l => (p x : Measure S)) t) := by
      have heq (x : X) :
          (Measure.pi fun _ : Fin l => (p x : Measure S)) t =
            ∑' s : Fin l → S,
              (Measure.pi fun _ : Fin l => (p x : Measure S)) {s} *
                (Measure.dirac s) t := by
        calc
          _ = (Measure.sum fun s : Fin l → S =>
              ((Measure.pi fun _ : Fin l => (p x : Measure S)) {s}) •
                Measure.dirac s) t := by
            exact congrArg (fun ν : Measure (Fin l → S) => ν t)
              (Measure.sum_smul_dirac
                (Measure.pi fun _ : Fin l => (p x : Measure S))).symm
          _ = _ := by
            first
            | rw [Measure.sum_apply _ ht]
              simp only [Measure.smul_apply, smul_eq_mul]
            | simp only [Measure.sum_apply, Measure.smul_apply, smul_eq_mul]
      have heqfun :
          (fun x => (Measure.pi fun _ : Fin l => (p x : Measure S)) t) =
            (fun x => ∑' s : Fin l → S,
              (Measure.pi fun _ : Fin l => (p x : Measure S)) {s} *
                (Measure.dirac s) t) :=
        funext heq
      rw [heqfun]
      first
      | exact Measurable.ennreal_tsum
          (fun s => (hsingle s).mul measurable_const)
      | exact Measurable.tsum
          (fun s => (hsingle s).mul measurable_const)
      | fun_prop
      | measurability
    exact Measure.measurable_of_measurable_coe _ heval

private lemma gibbs_samples_measurable (Q : ℕ → Mat k) (l : ℕ)
    (f : (Fin l → Joint c k) → ℝ) :
    Measurable (fun z : World c k =>
      samples (gibbsAt c Q z : Measure (Joint c k)) l f) := by
  have hm := finite_iid_law_measurable_aux
    (gibbsAt c Q) (gibbsAt_measurable c Q) l
  have hf : Measurable f := measurable_of_countable f
  have hfs : StronglyMeasurable f := hf.stronglyMeasurable
  let κ : Kernel (World c k) (Fin l → Joint c k) :=
    ⟨fun z => Measure.pi fun _ : Fin l =>
      (gibbsAt c Q z : Measure (Joint c k)), hm⟩
  haveI : IsMarkovKernel κ := ⟨fun z => by
    change IsProbabilityMeasure
      (Measure.pi fun _ : Fin l => (gibbsAt c Q z : Measure (Joint c k)))
    infer_instance⟩
  change Measurable (fun z => ∫ s, f s ∂κ z)
  exact (hfs.integral_kernel (κ := κ)).measurable

private lemma gibbs_samples_integrable (Q : ℕ → Mat k)
    {l : ℕ} {f : (Fin l → Joint c k) → ℝ} {K : ℝ} (hf : ∀ s, |f s| ≤ K) :
    Integrable (fun z => samples (gibbsAt c Q z : Measure (Joint c k)) l f)
      (worldLaw c Q) := by
  refine (integrable_const K).mono'
    (gibbs_samples_measurable c Q l f).aestronglyMeasurable ?_
  exact Eventually.of_forall fun z => by
    simpa only [Real.norm_eq_abs] using
      samples_abs_le_aux (gibbsAt c Q z : Measure (Joint c k)) hf

private lemma replica_pair_integrable (Q : ℕ → Mat k)
    {l : ℕ} {f : (Fin l → Joint c k) → ℝ} {K : ℝ} (hf : ∀ s, |f s| ≤ K) :
    Integrable (fun s : ℕ → Joint c k => f (fun b => s b)) (replicaLaw c Q) := by
  haveI : IsProbabilityMeasure (replicaLaw c Q) := replicaLaw_prob c Q
  have hm : Measurable (fun s : ℕ → Joint c k => f (fun b : Fin l => s b)) :=
    (measurable_of_countable f).comp
      (measurable_pi_iff.mpr fun b : Fin l => measurable_pi_apply (b : ℕ))
  refine (integrable_const K).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun s => by
    simpa only [Real.norm_eq_abs] using hf (fun b => s b)

private lemma world_add_preserving {Q δ : ℕ → Mat k}
    (hQ : ∀ m, (Q m).PosSemidef) (hδ : ∀ m, (δ m).PosSemidef) (y : ℝ) :
    MeasurePreserving
      (fun p : World c k × Marks c k =>
        ((p.1.1, fun v => p.1.2 v + y • p.2 v) : World c k))
      ((worldLaw c Q).prod (marksLaw c δ))
      (worldLaw c (fun m => Q m + y ^ 2 • δ m)) := by
  refine ⟨?_, world_add c hQ hδ y⟩
  fun_prop

private lemma fresh_log_integrals {Q δ : ℕ → Mat k}
    (hQ : ∀ m, (Q m).PosSemidef) (hδ : ∀ m, (δ m).PosSemidef)
    {V : ℝ} (hV : ∀ i, tot δ c.r i i ≤ V) (y : ℝ) :
    Integrable
        (fun z => ∫ ω, logMean (gibbsAt c Q z : Measure (Joint c k))
          (wick (treeCov c δ) y (field c ω)) ∂marksLaw c δ)
        (worldLaw c Q) ∧
      Integrable
        (fun z => samples (gibbsAt c Q z : Measure (Joint c k)) 2
          (fun s => treeCov c δ (s 0) (s 1)))
        (worldLaw c Q) ∧
      Phi c (fun m => Q m + y ^ 2 • δ m) - Phi c Q =
        ∫ z, ∫ ω, logMean (gibbsAt c Q z : Measure (Joint c k))
          (wick (treeCov c δ) y (field c ω))
          ∂marksLaw c δ ∂worldLaw c Q := by
  have hN : Integrable
      (fun p : World c k × Marks c k =>
        logPart c (fun m => Q m + y ^ 2 • δ m)
          (p.1.1, fun v => p.1.2 v + y • p.2 v))
      ((worldLaw c Q).prod (marksLaw c δ)) := by
    exact (world_add_preserving c hQ hδ y).integrable_comp_of_integrable
      (logPart_integrable c _)
  have hP : Integrable
      (fun p : World c k × Marks c k => logPart c Q p.1)
      ((worldLaw c Q).prod (marksLaw c δ)) := by
    exact (measurePreserving_fst :
      MeasurePreserving (Prod.fst : World c k × Marks c k → World c k)
        ((worldLaw c Q).prod (marksLaw c δ))
        (worldLaw c Q)).integrable_comp_of_integrable
      (logPart_integrable c Q)
  have hJ : Integrable
      (fun p : World c k × Marks c k =>
        logMean (gibbsAt c Q p.1 : Measure (Joint c k))
          (wick (treeCov c δ) y (field c p.2)))
      ((worldLaw c Q).prod (marksLaw c δ)) := by
    refine (hN.sub hP).congr ?_
    filter_upwards [fresh_ae c hQ hδ y] with p hp
    change logPart c (fun m => Q m + y ^ 2 • δ m)
      (p.1.1, fun v => p.1.2 v + y • p.2 v) - logPart c Q p.1 = _
    rw [hp.1]
    ring
  have hL : Integrable
      (fun z => ∫ ω, logMean (gibbsAt c Q z : Measure (Joint c k))
        (wick (treeCov c δ) y (field c ω)) ∂marksLaw c δ)
      (worldLaw c Q) := by
    first
    | exact hJ.integral_prod_left
    | exact hJ.integral_prod_right
  refine ⟨hL, ?_, ?_⟩
  · exact gibbs_samples_integrable c Q (l := 2)
      (f := fun s => treeCov c δ (s 0) (s 1))
      (fun s => treeCov_abs_le c hδ hV (s 0) (s 1))
  · have hPint :
        (∫ p : World c k × Marks c k, logPart c Q p.1
          ∂(worldLaw c Q).prod (marksLaw c δ)) = Phi c Q := by
      rw [integral_prod _ hP]
      simp [Phi]
    calc
      Phi c (fun m => Q m + y ^ 2 • δ m) - Phi c Q =
          (∫ p, logPart c Q p.1 +
            logMean (gibbsAt c Q p.1 : Measure (Joint c k))
              (wick (treeCov c δ) y (field c p.2))
            ∂(worldLaw c Q).prod (marksLaw c δ)) - Phi c Q := by
        rw [Phi_fresh c hQ hδ y]
      _ = ∫ p, logMean (gibbsAt c Q p.1 : Measure (Joint c k))
          (wick (treeCov c δ) y (field c p.2))
          ∂(worldLaw c Q).prod (marksLaw c δ) := by
        rw [integral_add hP hJ, hPint]
        ring
      _ = _ := integral_prod _ hJ

theorem Phi_compare {Q δ : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef) (hδ : ∀ m, (δ m).PosSemidef)
    {V : ℝ} (hV : ∀ i, tot δ c.r i i ≤ V) :
    Phi c Q - V / 2 ≤ Phi c (fun m => Q m + δ m) ∧ Phi c (fun m => Q m + δ m) ≤ Phi c Q := by
  rcases fresh_log_integrals c hQ hδ hV (1 : ℝ) with ⟨hL, _, hPhi⟩
  let L : World c k → ℝ := fun z =>
    ∫ ω, logMean (gibbsAt c Q z : Measure (Joint c k))
      (wick (treeCov c δ) 1 (field c ω)) ∂marksLaw c δ
  change Integrable L (worldLaw c Q) at hL
  have hPhi' : Phi c (fun m => Q m + δ m) - Phi c Q =
      ∫ z, L z ∂worldLaw c Q := by
    simpa only [one_pow, one_smul] using hPhi
  have hbounds (z : World c k) : -(V / 2) ≤ L z ∧ L z ≤ 0 := by
    have hh := mix_log (gibbsAt c Q z : Measure (Joint c k))
      (field_gauss c hδ) (fun s t => treeCov_abs_le c hδ hV s t) (1 : ℝ)
    exact ⟨by simpa only [one_pow, one_mul] using hh.2.2, hh.2.1⟩
  have hu : (∫ z, L z ∂worldLaw c Q) ≤ 0 := by
    calc
      _ ≤ ∫ _z : World c k, (0 : ℝ) ∂worldLaw c Q :=
        integral_mono hL (integrable_const _) (fun z => (hbounds z).2)
      _ = 0 := by simp
  have hl : -(V / 2) ≤ ∫ z, L z ∂worldLaw c Q := by
    calc
      _ = ∫ _z : World c k, (-(V / 2)) ∂worldLaw c Q := by simp
      _ ≤ _ := integral_mono (integrable_const _) hL (fun z => (hbounds z).1)
  constructor <;> linarith

private lemma pair_change_aux {Q δ : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef)
    (hδ : ∀ m, (δ m).PosSemidef) {V : ℝ} (hV : ∀ i, tot δ c.r i i ≤ V) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) {f : (Fin 2 → Joint c k) → ℝ} (hf : ∀ s, |f s| ≤ 1) :
    |∫ s, f (fun b => s b) ∂replicaLaw c (fun m => Q m + h • δ m) -
      ∫ s, f (fun b => s b) ∂replicaLaw c Q| ≤ 100 * Real.exp (10 * V) * Real.sqrt h := by
  let B : World c k × Marks c k → ℝ := fun p =>
    samples (boost (gibbsAt c Q p.1 : Measure (Joint c k))
      (wick (treeCov c δ) (Real.sqrt h) (field c p.2)) : Measure (Joint c k)) 2 f
  let A : World c k → ℝ := fun z => ∫ ω, B (z, ω) ∂marksLaw c δ
  let S : World c k → ℝ := fun z =>
    samples (gibbsAt c Q z : Measure (Joint c k)) 2 f
  have hN : Integrable
      (fun p : World c k × Marks c k =>
        samples
          (gibbsAt c (fun m => Q m + (Real.sqrt h) ^ 2 • δ m)
            (p.1.1, fun v => p.1.2 v + Real.sqrt h • p.2 v) :
              Measure (Joint c k)) 2 f)
      ((worldLaw c Q).prod (marksLaw c δ)) := by
    exact (world_add_preserving c hQ hδ (Real.sqrt h)).integrable_comp_of_integrable
      (gibbs_samples_integrable c (fun m => Q m + (Real.sqrt h) ^ 2 • δ m) hf)
  have hB : Integrable B ((worldLaw c Q).prod (marksLaw c δ)) := by
    refine hN.congr ?_
    filter_upwards [fresh_ae c hQ hδ (Real.sqrt h)] with p hp
    change samples
      (gibbsAt c (fun m => Q m + (Real.sqrt h) ^ 2 • δ m)
        (p.1.1, fun v => p.1.2 v + Real.sqrt h • p.2 v) :
          Measure (Joint c k)) 2 f = B p
    rw [hp.2]
  have hA : Integrable A (worldLaw c Q) := by
    first
    | exact hB.integral_prod_left
    | exact hB.integral_prod_right
  have hS : Integrable S (worldLaw c Q) :=
    gibbs_samples_integrable c Q hf
  have hrepnew :
      (∫ s, f (fun b => s b) ∂replicaLaw c (fun m => Q m + h • δ m)) =
        ∫ z, A z ∂worldLaw c Q := by
    calc
      _ = ∫ p, B p ∂(worldLaw c Q).prod (marksLaw c δ) := by
        simpa only [B, Real.sq_sqrt h0] using
          (replica_fresh c hQ hδ (Real.sqrt h) hf)
      _ = _ := integral_prod B hB
  have hrepold :
      (∫ s, f (fun b => s b) ∂replicaLaw c Q) =
        ∫ z, S z ∂worldLaw c Q :=
    replica_mean c Q hf
  have hb (z : World c k) :
      |A z - S z| ≤ 100 * Real.exp (10 * V) * Real.sqrt h := by
    exact mix_two (gibbsAt c Q z : Measure (Joint c k))
      (field_gauss c hδ) (fun s t => treeCov_abs_le c hδ hV s t) h0 h1 hf
  rw [hrepnew, hrepold]
  calc
    |(∫ z, A z ∂worldLaw c Q) - ∫ z, S z ∂worldLaw c Q| =
        |∫ z, A z - S z ∂worldLaw c Q| := by
      rw [integral_sub hA hS]
    _ ≤ ∫ z, |A z - S z| ∂worldLaw c Q := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm
          (fun z : World c k => A z - S z) (μ := worldLaw c Q))
    _ ≤ ∫ _z : World c k,
        (100 * Real.exp (10 * V) * Real.sqrt h) ∂worldLaw c Q :=
      integral_mono (hA.sub hS).abs (integrable_const _) hb
    _ = 100 * Real.exp (10 * V) * Real.sqrt h := by simp

theorem pair_change {Q δ : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef)
    (hδ : ∀ m, (δ m).PosSemidef) {V : ℝ} (hV : ∀ i, tot δ c.r i i ≤ V) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) {f : (Fin 2 → Joint c k) → ℝ} (hf : ∀ s, |f s| ≤ 1) :
    |∫ s, f (fun b => s b) ∂replicaLaw c (fun m => Q m + h • δ m) -
      ∫ s, f (fun b => s b) ∂replicaLaw c Q| ≤ 100 * Real.exp (10 * V) * Real.sqrt h := by
  exact pair_change_aux c hQ hδ hV h0 h1 hf

theorem Phi_step {Q δ : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef)
    (hδ : ∀ m, (δ m).PosSemidef) {V : ℝ} (hV : ∀ i, tot δ c.r i i ≤ V) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) :
    |Phi c (fun m => Q m + h • δ m) - Phi c Q +
      h / 2 * ∫ s, treeCov c δ (s 0) (s 1) ∂replicaLaw c Q| ≤
        100 * Real.exp (10 * V) * (h * Real.sqrt h) := by
  rcases fresh_log_integrals c hQ hδ hV (Real.sqrt h) with ⟨hL, hS, hPhi⟩
  let L : World c k → ℝ := fun z =>
    ∫ ω, logMean (gibbsAt c Q z : Measure (Joint c k))
      (wick (treeCov c δ) (Real.sqrt h) (field c ω)) ∂marksLaw c δ
  let S : World c k → ℝ := fun z =>
    samples (gibbsAt c Q z : Measure (Joint c k)) 2
      (fun s => treeCov c δ (s 0) (s 1))
  change Integrable L (worldLaw c Q) at hL
  change Integrable S (worldLaw c Q) at hS
  have hPhi' : Phi c (fun m => Q m + h • δ m) - Phi c Q =
      ∫ z, L z ∂worldLaw c Q := by
    simpa only [Real.sq_sqrt h0] using hPhi
  have hrep : (∫ s, treeCov c δ (s 0) (s 1) ∂replicaLaw c Q) =
      ∫ z, S z ∂worldLaw c Q := by
    exact replica_mean c Q (l := 2)
      (f := fun s => treeCov c δ (s 0) (s 1))
      (fun s => treeCov_abs_le c hδ hV (s 0) (s 1))
  have hb (z : World c k) :
      |L z + h / 2 * S z| ≤ 100 * Real.exp (10 * V) * (h * Real.sqrt h) := by
    exact mix_first_order (gibbsAt c Q z : Measure (Joint c k))
      (field_gauss c hδ) (fun s t => treeCov_abs_le c hδ hV s t) h0 h1
  rw [hPhi', hrep]
  calc
    |(∫ z, L z ∂worldLaw c Q) + h / 2 * (∫ z, S z ∂worldLaw c Q)| =
        |∫ z, L z + h / 2 * S z ∂worldLaw c Q| := by
      rw [integral_add hL (hS.const_mul (h / 2)), integral_const_mul]
    _ ≤ ∫ z, |L z + h / 2 * S z| ∂worldLaw c Q := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm
          (fun z : World c k => L z + h / 2 * S z) (μ := worldLaw c Q))
    _ ≤ ∫ _z : World c k,
        (100 * Real.exp (10 * V) * (h * Real.sqrt h)) ∂worldLaw c Q :=
      integral_mono (hL.add (hS.const_mul (h / 2))).abs (integrable_const _) hb
    _ = 100 * Real.exp (10 * V) * (h * Real.sqrt h) := by simp

private lemma phi_slope_aux {Q δ ε : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef)
    (hδ : ∀ m, (δ m).PosSemidef) (hε : ∀ m, (ε m).PosSemidef)
    (hQε : ∀ m, (Q m - ε m).PosSemidef) :
    Tendsto (fun h : ℝ => (Phi c (fun m => Q m + h • (δ m - ε m)) - Phi c Q) / h)
      (𝓝[>] 0) (𝓝 (-(∫ s, (treeCov c δ (s 0) (s 1) - treeCov c ε (s 0) (s 1))
        ∂replicaLaw c Q) / 2)) := by
  classical
  let V : ℝ := ∑ i : Fin k, (|tot δ c.r i i| + |tot ε c.r i i|)
  have hV0 : 0 ≤ V := by
    exact Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsum (i : Fin k) : |tot δ c.r i i| + |tot ε c.r i i| ≤ V := by
    exact Finset.single_le_sum
      (fun j _ => add_nonneg (abs_nonneg (tot δ c.r j j))
        (abs_nonneg (tot ε c.r j j)))
      (Finset.mem_univ i)
  have hVδ : ∀ i, tot δ c.r i i ≤ V := by
    intro i
    have := hsum i
    have := le_abs_self (tot δ c.r i i)
    have := abs_nonneg (tot ε c.r i i)
    linarith
  have hVε : ∀ i, tot ε c.r i i ≤ V := by
    intro i
    have := hsum i
    have := le_abs_self (tot ε c.r i i)
    have := abs_nonneg (tot δ c.r i i)
    linarith
  let C : ℝ := 100 * Real.exp (10 * V)
  let W : ℝ := 2 * V + 1
  let K : ℝ := 2 * C + W * C / 2
  let f : (Fin 2 → Joint c k) → ℝ := fun s =>
    treeCov c δ (s 0) (s 1) - treeCov c ε (s 0) (s 1)
  let I : (ℕ → Mat k) → ℝ := fun P =>
    ∫ s, f (fun b => s b) ∂replicaLaw c P
  have hW : 0 < W := by
    dsimp [W]
    linarith
  have hf (s : Fin 2 → Joint c k) : |f s| ≤ 2 * V := by
    calc
      |f s| ≤ |treeCov c δ (s 0) (s 1)| +
          |treeCov c ε (s 0) (s 1)| := by
        simpa only [f, Real.norm_eq_abs] using
          (norm_sub_le (treeCov c δ (s 0) (s 1))
            (treeCov c ε (s 0) (s 1)))
      _ ≤ V + V :=
        add_le_add (treeCov_abs_le c hδ hVδ (s 0) (s 1))
          (treeCov_abs_le c hε hVε (s 0) (s 1))
      _ = 2 * V := by ring
  have hfnorm (s : Fin 2 → Joint c k) : |f s / W| ≤ 1 := by
    rw [abs_div, abs_of_pos hW]
    apply (div_le_iff₀ hW).mpr
    have := hf s
    dsimp [W]
    linarith
  have hI (P : ℕ → Mat k) :
      I P = (∫ s, treeCov c δ (s 0) (s 1) ∂replicaLaw c P) -
        ∫ s, treeCov c ε (s 0) (s 1) ∂replicaLaw c P := by
    change (∫ s, treeCov c δ (s 0) (s 1) -
      treeCov c ε (s 0) (s 1) ∂replicaLaw c P) = _
    exact integral_sub
      (replica_pair_integrable c P (l := 2)
        (f := fun s => treeCov c δ (s 0) (s 1))
        (fun s => treeCov_abs_le c hδ hVδ (s 0) (s 1)))
      (replica_pair_integrable c P (l := 2)
        (f := fun s => treeCov c ε (s 0) (s 1))
        (fun s => treeCov_abs_le c hε hVε (s 0) (s 1)))
  have hbound (h : ℝ) (h0 : 0 < h) (h1 : h ≤ 1) :
      |(Phi c (fun m => Q m + h • (δ m - ε m)) - Phi c Q) / h -
        (-I Q / 2)| ≤ K * Real.sqrt h := by
    let R : ℕ → Mat k := fun m => (1 - h) • Q m + h • (Q m - ε m)
    have hR : ∀ m, (R m).PosSemidef := by
      intro m
      change ((1 - h) • Q m + h • (Q m - ε m)).PosSemidef
      apply Matrix.PosSemidef.add
      · first
        | exact (hQ m).smul (sub_nonneg.mpr h1)
        | exact Matrix.PosSemidef.smul (sub_nonneg.mpr h1) (hQ m)
        | exact (hQ m).smul (1 - h) (sub_nonneg.mpr h1)
      · first
        | exact (hQε m).smul h0.le
        | exact Matrix.PosSemidef.smul h0.le (hQε m)
        | exact (hQε m).smul h h0.le
    have hQR : (fun m => R m + h • ε m) = Q := by
      funext m
      ext i j
      simp only [R, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hnew : (fun m => R m + h • δ m) =
        (fun m => Q m + h • (δ m - ε m)) := by
      funext m
      ext i j
      simp only [R, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    let Id : ℝ := ∫ s, treeCov c δ (s 0) (s 1) ∂replicaLaw c R
    let Ie : ℝ := ∫ s, treeCov c ε (s 0) (s 1) ∂replicaLaw c R
    have hIR : I R = Id - Ie := hI R
    have hd := Phi_step c hR hδ hVδ h0.le h1
    have he := Phi_step c hR hε hVε h0.le h1
    rw [hnew] at hd
    rw [hQR] at he
    have hp := pair_change c hR hε hVε h0.le h1
      (f := fun s => f s / W) hfnorm
    rw [hQR] at hp
    simp only [integral_div] at hp
    change |I Q / W - I R / W| ≤ C * Real.sqrt h at hp
    rw [← sub_div, abs_div, abs_of_pos hW] at hp
    have hpair : |I Q - I R| ≤ W * C * Real.sqrt h := by
      calc
        _ ≤ (C * Real.sqrt h) * W := (div_le_iff₀ hW).mp hp
        _ = W * C * Real.sqrt h := by ring
    have hstep :
        |Phi c (fun m => Q m + h • (δ m - ε m)) - Phi c Q +
          h / 2 * I R| ≤ 2 * C * (h * Real.sqrt h) := by
      calc
        _ = |(Phi c (fun m => Q m + h • (δ m - ε m)) - Phi c R +
              h / 2 * Id) -
            (Phi c Q - Phi c R + h / 2 * Ie)| := by
          rw [hIR]
          congr 1
          ring
        _ ≤ |Phi c (fun m => Q m + h • (δ m - ε m)) - Phi c R +
              h / 2 * Id| +
            |Phi c Q - Phi c R + h / 2 * Ie| := by
          simpa only [Real.norm_eq_abs] using
            (norm_sub_le
              (Phi c (fun m => Q m + h • (δ m - ε m)) - Phi c R + h / 2 * Id)
              (Phi c Q - Phi c R + h / 2 * Ie))
        _ ≤ C * (h * Real.sqrt h) + C * (h * Real.sqrt h) :=
          add_le_add hd he
        _ = 2 * C * (h * Real.sqrt h) := by ring
    have herr :
        |Phi c (fun m => Q m + h • (δ m - ε m)) - Phi c Q +
          h / 2 * I Q| ≤ K * (h * Real.sqrt h) := by
      calc
        _ = |(Phi c (fun m => Q m + h • (δ m - ε m)) - Phi c Q +
              h / 2 * I R) + (h / 2) * (I Q - I R)| := by
          congr 1
          ring
        _ ≤ |Phi c (fun m => Q m + h • (δ m - ε m)) - Phi c Q +
              h / 2 * I R| + |(h / 2) * (I Q - I R)| :=
          abs_add_le _ _
        _ = |Phi c (fun m => Q m + h • (δ m - ε m)) - Phi c Q +
              h / 2 * I R| + (h / 2) * |I Q - I R| := by
          rw [abs_mul, abs_of_nonneg (div_nonneg h0.le (by norm_num))]
        _ ≤ 2 * C * (h * Real.sqrt h) +
            (h / 2) * (W * C * Real.sqrt h) :=
          add_le_add hstep
            (mul_le_mul_of_nonneg_left hpair (div_nonneg h0.le (by norm_num)))
        _ = K * (h * Real.sqrt h) := by
          dsimp [K]
          ring
    have heq :
        (Phi c (fun m => Q m + h • (δ m - ε m)) - Phi c Q) / h -
            (-I Q / 2) =
          (Phi c (fun m => Q m + h • (δ m - ε m)) - Phi c Q +
            h / 2 * I Q) / h := by
      field_simp [ne_of_gt h0]
      <;> ring
    rw [heq, abs_div, abs_of_pos h0]
    apply (div_le_iff₀ h0).mpr
    calc
      _ ≤ K * (h * Real.sqrt h) := herr
      _ = K * Real.sqrt h * h := by ring
  have ht : Tendsto (fun h : ℝ => K * Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => K * Real.sqrt h) :=
      continuous_const.mul Real.continuous_sqrt
    simpa only [Real.sqrt_zero, mul_zero] using
      (hc.tendsto (0 : ℝ)).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  apply Metric.tendsto_nhds.2
  intro η hη
  have hevent := (Metric.tendsto_nhds.1 ht) η hη
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hevent, hpos, hsmall] with h hh hh0 hh1
  rw [Real.dist_eq] at hh ⊢
  have hb := hbound h hh0 hh1.le
  exact lt_of_le_of_lt (hb.trans (le_abs_self _))
    (by simpa only [sub_zero] using hh)

/-- The derivative in a direction `δ - ε` which stays admissible for a short time. -/
theorem Phi_slope {Q δ ε : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef)
    (hδ : ∀ m, (δ m).PosSemidef) (hε : ∀ m, (ε m).PosSemidef)
    (hQε : ∀ m, (Q m - ε m).PosSemidef) :
    Tendsto (fun h : ℝ => (Phi c (fun m => Q m + h • (δ m - ε m)) - Phi c Q) / h)
      (𝓝[>] 0) (𝓝 (-(∫ s, (treeCov c δ (s 0) (s 1) - treeCov c ε (s 0) (s 1))
        ∂replicaLaw c Q) / 2)) := by
  exact phi_slope_aux c hQ hδ hε hQε

end SpinGlass.Aff
