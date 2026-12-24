-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffPhi
public import SpinGlass.Proofs.AffMix
public import SpinGlass.Proofs.AffBoost
public import SpinGlass.Proofs.SphSample

/-! Adding an independent field `y g` of covariance `y² δ` to the system: the free energy and
the replicas at `Q + y² δ` in terms of the Gibbs measure at `Q`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff
variable (c : FiniteLevels) {k : ℕ} [NeZero k]

private lemma leafBase_single (e : FiniteLevels.Env) (s : Joint c k) :
    leafBase c e {s} = (c.leafLaw e : Measure c.Leaf) {s.1} := by
  unfold leafBase
  rw [show ({s} : Set (Joint c k)) = {s.1} ×ˢ {s.2} by
    ext t; simp [Prod.ext_iff], Measure.prod_prod, Measure.count_singleton, mul_one]

private lemma field_meas (s : Joint c k) : Measurable fun ω : Marks c k => field c ω s := by
  unfold field
  refine Finset.measurable_sum _ fun m _ => ?_
  have h1 : Measurable fun v : Vec k => v s.2 := by fun_prop
  exact h1.comp (measurable_pi_apply (m, c.ancestor s.1 (m + 1)))

private lemma gibbsAt_measurable_core (Q : ℕ → Mat k) :
    Measurable (gibbsAt c Q) := by
  refine boost_measurable (fun s => ?_) fun s => ?_
  · simp only [leafBase_single]
    exact (Measure.measurable_coe (measurableSet_singleton _)).comp
      (measurable_subtype_coe.comp (c.measurable_leafLaw.comp measurable_fst))
  · unfold ham
    exact ((field_meas c s).comp measurable_snd).sub_const _

theorem gibbsAt_measurable (Q : ℕ → Mat k) : Measurable (gibbsAt c Q) := by
  exact gibbsAt_measurable_core c Q

instance (Q : ℕ → Mat k) : IsProbabilityMeasure (marksLaw c Q) := by
  unfold marksLaw gauss; infer_instance

instance (Q : ℕ → Mat k) : IsProbabilityMeasure (worldLaw c Q) := by
  unfold worldLaw; infer_instance

theorem replicaLaw_prob (Q : ℕ → Mat k) : IsProbabilityMeasure (replicaLaw c Q) := by
  unfold replicaLaw
  exact isProbabilityMeasure_bind
    (measurable_iid (gibbsAt_measurable c Q)).aemeasurable
    (Filter.Eventually.of_forall fun _ => inferInstance)

private lemma samples_family_measurable {X S : Type}
    [MeasurableSpace X] [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S]
    (p : X → ProbabilityMeasure S) (hp : Measurable p)
    (l : ℕ) {f : (Fin l → S) → ℝ} {K : ℝ} (hf : ∀ s, |f s| ≤ K) :
    Measurable (fun x => samples (p x : Measure S) l f) := by
  have hpi : Measurable fun x => Measure.pi fun _ : Fin l => (p x : Measure S) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
      isPiSystem_pi ?_
    rintro _ ⟨t, ht, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe (ht i (Set.mem_univ i))).comp (measurable_subtype_coe.comp hp)
  have hm : Measurable f := measurable_of_countable f
  have he : (fun x => samples (p x : Measure S) l f) = fun x =>
      (∫⁻ s, ENNReal.ofReal (f s + K) ∂Measure.pi fun _ : Fin l => (p x : Measure S)).toReal -
        K := by
    funext x
    have hi : Integrable f (Measure.pi fun _ : Fin l => (p x : Measure S)) :=
      Integrable.of_bound hm.aestronglyMeasurable K
        (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hf s)
    rw [← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun s => by
        have := (abs_le.1 (hf s)).1
        simp only [Pi.zero_apply]; linarith)
      (hm.add_const K).aestronglyMeasurable, integral_add hi (integrable_const _)]
    simp [samples]
  rw [he]
  exact (((Measure.measurable_lintegral (hm.add_const K).ennreal_ofReal).comp
    hpi).ennreal_toReal).sub_const K

private def iid {X S : Type} [MeasurableSpace X] [MeasurableSpace S]
    {p : X → ProbabilityMeasure S} (hp : Measurable p) : Kernel X (ℕ → S) :=
  ⟨fun x => Measure.infinitePi fun _ : ℕ => (p x : Measure S), measurable_iid hp⟩

private instance {X S : Type} [MeasurableSpace X] [MeasurableSpace S]
    {p : X → ProbabilityMeasure S} (hp : Measurable p) : IsMarkovKernel (iid hp) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ =>
    (p x : Measure S)))⟩

private lemma bind_eq {X S : Type} [MeasurableSpace X] [MeasurableSpace S]
    (P : Measure X) [IsProbabilityMeasure P] {p : X → ProbabilityMeasure S} (hp : Measurable p) :
    (P.bind fun x => Measure.infinitePi fun _ : ℕ => (p x : Measure S)) =
      (sampled P p).map Prod.snd := by
  have h1 : sampled P p = P ⊗ₘ iid hp := by
    rw [Measure.compProd_eq_comp_prod, sampled]
    congr 1
    funext x
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
    rfl
  rw [h1]
  exact (Measure.snd_compProd P (iid hp)).symm

private lemma iid_bind_mean {X S : Type}
    [MeasurableSpace X] [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S]
    (P : Measure X) [IsProbabilityMeasure P]
    (p : X → ProbabilityMeasure S) (hp : Measurable p)
    {l : ℕ} {f : (Fin l → S) → ℝ} {K : ℝ}
    (hf : ∀ s, |f s| ≤ K) :
    ∫ s, f (fun b => s b)
        ∂(P.bind fun x => Measure.infinitePi fun _ : ℕ => (p x : Measure S)) =
      ∫ x, samples (p x : Measure S) l f ∂P := by
  have hm : Measurable f := measurable_of_countable f
  have hr : Measurable fun (ω : ℕ → S) (b : Fin l) => ω b := by fun_prop
  have := Sph.sampled_prob (P := P) hp
  have h5 := integral_map (μ := sampled P p) (φ := Prod.snd)
    (f := fun s : ℕ → S => f fun b : Fin l => s b) measurable_snd.aemeasurable
    (hm.comp hr).aestronglyMeasurable
  rw [bind_eq P hp, h5]
  refine Sph.integral_sampled hp l (Φ := fun _ => f) (hm.comp measurable_snd) ?_
  exact Integrable.of_bound ((hm.comp hr).comp measurable_snd).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hf _)

/-- The mean of a function of `l` replicas. -/
theorem replica_mean (Q : ℕ → Mat k) {l : ℕ} {f : (Fin l → Joint c k) → ℝ} {K : ℝ}
    (hf : ∀ s, |f s| ≤ K) :
    ∫ s, f (fun b => s b) ∂replicaLaw c Q =
      ∫ z, samples (gibbsAt c Q z : Measure (Joint c k)) l f ∂worldLaw c Q := by
  exact iid_bind_mean (worldLaw c Q) (gibbsAt c Q) (gibbsAt_measurable c Q) hf

private lemma iid_bind_swap {X S : Type}
    [MeasurableSpace X] [MeasurableSpace S]
    (P : Measure X) [IsProbabilityMeasure P]
    (p : X → ProbabilityMeasure S) (hp : Measurable p)
    (a b : ℕ) :
    MeasurePreserving (fun (s : ℕ → S) j => s (Equiv.swap a b j))
      (P.bind fun x => Measure.infinitePi fun _ : ℕ => (p x : Measure S))
      (P.bind fun x => Measure.infinitePi fun _ : ℕ => (p x : Measure S)) := by
  have hm : Measurable (fun (s : ℕ → S) j => s (Equiv.swap a b j)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (Equiv.swap a b j)
  refine ⟨hm, ?_⟩
  have hg : Measurable fun z : X × (ℕ → S) => (z.1, fun j => z.2 (Equiv.swap a b j)) :=
    measurable_fst.prodMk (hm.comp measurable_snd)
  rw [bind_eq P hp]
  conv_rhs => rw [← Sph.sampled_perm (P := P) hp (Equiv.swap a b)]
  rw [Measure.map_map hm measurable_snd, Measure.map_map measurable_snd hg]
  rfl

/-- Exchanging two replicas does not change the law. -/
theorem replica_swap (Q : ℕ → Mat k) (a b : ℕ) :
    MeasurePreserving (fun (s : ℕ → Joint c k) j => s (Equiv.swap a b j)) (replicaLaw c Q)
      (replicaLaw c Q) := by
  exact iid_bind_swap (worldLaw c Q) (gibbsAt c Q) (gibbsAt_measurable c Q) a b

private lemma add_world_measurable (y : ℝ) :
    Measurable (fun p : World c k × Marks c k =>
      ((p.1.1, fun v => p.1.2 v + y • p.2 v) : World c k)) := by
  refine measurable_fst.fst.prodMk (measurable_pi_iff.mpr ?_)
  intro v
  exact ((measurable_pi_apply v).comp measurable_fst.snd).add
    (((measurable_pi_apply v).comp measurable_snd).const_smul y)

private lemma field_add_smul (ω ω' : Marks c k) (y : ℝ) (s : Joint c k) :
    field c (fun v => ω v + y • ω' v) s =
      field c ω s + y * field c ω' s := by
  unfold field
  change
    (∑ m : Fin c.r,
      (ω (m, c.ancestor s.1 (m + 1)) s.2 +
        y * ω' (m, c.ancestor s.1 (m + 1)) s.2)) =
      (∑ m : Fin c.r, ω (m, c.ancestor s.1 (m + 1)) s.2) +
        y * ∑ m : Fin c.r, ω' (m, c.ancestor s.1 (m + 1)) s.2
  rw [Finset.sum_add_distrib, Finset.mul_sum]

private lemma tot_add_smul_apply (Q δ : ℕ → Mat k) (a : ℝ)
    (j : ℕ) (i i' : Fin k) :
    tot (fun m => Q m + a • δ m) j i i' =
      tot Q j i i' + a * tot δ j i i' := by
  have h : tot (fun m => Q m + a • δ m) j = tot Q j + a • tot δ j := by
    simp only [tot, Finset.sum_add_distrib, Finset.smul_sum]
  exact congrArg (fun A : Mat k => A i i') h

private lemma ham_add_wick (Q δ : ℕ → Mat k)
    (ω ω' : Marks c k) (y : ℝ) (s : Joint c k) :
    ham c (fun m => Q m + y ^ 2 • δ m) (fun v => ω v + y • ω' v) s =
      ham c Q ω s + wick (treeCov c δ) y (field c ω') s := by
  simp only [ham, field_add_smul, tot_add_smul_apply, wick, treeCov, meet_self]
  ring

private lemma treeCov_bounded (δ : ℕ → Mat k) :
    ∃ V : ℝ, ∀ s t : Joint c k, |treeCov c δ s t| ≤ V := by
  classical
  refine ⟨∑ j : Fin (c.r + 1) × Fin k × Fin k,
    |tot δ j.1 j.2.1 j.2.2|, ?_⟩
  intro s t
  exact Finset.single_le_sum
    (fun j _ => abs_nonneg (tot δ j.1 j.2.1 j.2.2))
    (Finset.mem_univ (c.meet s.1 t.1, s.2, t.2))

private lemma wick_integrable_probability (δ : ℕ → Mat k)
    (hδ : ∀ m, (δ m).PosSemidef)
    (μ : Measure (Joint c k)) [IsProbabilityMeasure μ] (y : ℝ) :
    ∀ᵐ ω ∂marksLaw c δ,
      Integrable (fun s => Real.exp (wick (treeCov c δ) y (field c ω) s)) μ ∧
        0 < ∫ s, Real.exp (wick (treeCov c δ) y (field c ω) s) ∂μ := by
  obtain ⟨V, hV⟩ := treeCov_bounded c δ
  filter_upwards [mix_integrable μ (field_gauss c hδ) hV y 0] with ω hω
  exact ⟨hω.1, hω.2.2⟩

variable {Q δ : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef) (hδ : ∀ m, (δ m).PosSemidef) (y : ℝ)
include hQ hδ

private lemma integral_add_world (F : World c k → ℝ)
    (hF : AEStronglyMeasurable F (worldLaw c (fun m => Q m + y ^ 2 • δ m))) :
    ∫ z, F z ∂worldLaw c (fun m => Q m + y ^ 2 • δ m) =
      ∫ p : World c k × Marks c k,
        F (p.1.1, fun v => p.1.2 v + y • p.2 v)
          ∂(worldLaw c Q).prod (marksLaw c δ) := by
  rw [← world_add c hQ hδ y]
  exact integral_map (add_world_measurable c y).aemeasurable
    (by simpa only [world_add c hQ hδ y] using hF)

private lemma fresh_tilt_ae :
    ∀ᵐ p ∂(worldLaw c Q).prod (marksLaw c δ),
      logMean (leafBase c p.1.1)
          (fun s => ham c Q p.1.2 s + wick (treeCov c δ) y (field c p.2) s) =
        logPart c Q p.1 + logMean (gibbsAt c Q p.1 : Measure (Joint c k))
          (wick (treeCov c δ) y (field c p.2)) ∧
      boost (leafBase c p.1.1)
          (fun s => ham c Q p.1.2 s + wick (treeCov c δ) y (field c p.2) s) =
        boost (gibbsAt c Q p.1 : Measure (Joint c k))
          (wick (treeCov c δ) y (field c p.2)) := by
  have h1 : ∀ᵐ z ∂worldLaw c Q,
      Integrable (fun s : Joint c k => Real.exp (ham c Q z.2 s)) (leafBase c z.1) := by
    filter_upwards [(leafLog_integrable c (Q := Q) (start_moderate c Q)).2] with z hz
    exact exp_ham_integrable c Q z hz
  have hW : ∀ s : Joint c k, Measurable fun p : World c k × Marks c k =>
      wick (treeCov c δ) y (field c p.2) s := fun s => by
    unfold wick
    exact (((field_meas c s).comp measurable_snd).const_mul y).sub_const _
  have hset : MeasurableSet {p : World c k × Marks c k | (∑' s : Joint c k,
      ENNReal.ofReal (Real.exp (wick (treeCov c δ) y (field c p.2) s)) *
        (gibbsAt c Q p.1 : Measure (Joint c k)) {s}) < ⊤} := by
    refine measurableSet_lt (Measurable.tsum fun s => ?_) measurable_const
    refine (Real.measurable_exp.comp (hW s)).ennreal_ofReal.mul ?_
    exact (Measure.measurable_coe (measurableSet_singleton _)).comp
      (measurable_subtype_coe.comp ((gibbsAt_measurable c Q).comp measurable_fst))
  have h2 : ∀ᵐ p ∂(worldLaw c Q).prod (marksLaw c δ), (∑' s : Joint c k,
      ENNReal.ofReal (Real.exp (wick (treeCov c δ) y (field c p.2) s)) *
        (gibbsAt c Q p.1 : Measure (Joint c k)) {s}) < ⊤ := by
    refine (Measure.ae_prod_iff_ae_ae hset).2 (Filter.Eventually.of_forall fun z => ?_)
    filter_upwards [wick_integrable_probability c δ hδ
      (gibbsAt c Q z : Measure (Joint c k)) y] with ω hω
    have h3 := (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le)).1 hω.1.2
    rwa [lintegral_countable'] at h3
  have h1' : ∀ᵐ p ∂(worldLaw c Q).prod (marksLaw c δ),
      Integrable (fun s : Joint c k => Real.exp (ham c Q p.1.2 s)) (leafBase c p.1.1) :=
    Measure.quasiMeasurePreserving_fst.ae h1
  filter_upwards [h1', h2] with p hp1 hp2
  have hne : NeZero (leafBase c p.1.1 : Measure (Joint c k)) := by
    refine ⟨fun h0 => ?_⟩
    have h3 := congrArg (fun m : Measure (Joint c k) => m Set.univ) h0
    simp only [leafBase, Measure.coe_zero, Pi.zero_apply] at h3
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at h3
    exact absurd h3 (by simp [Measure.count_eq_zero_iff, NeZero.ne k])
  have hG : (gibbsAt c Q p.1 : Measure (Joint c k)) =
      (leafBase c p.1.1).tilted (ham c Q p.1.2) := boost_tilted hp1
  have hWi : Integrable (fun s => Real.exp (wick (treeCov c δ) y (field c p.2) s))
      (gibbsAt c Q p.1 : Measure (Joint c k)) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le),
      lintegral_countable']
    exact hp2
  constructor
  · have hA := integral_exp_pos hp1
    have hB := integral_exp_pos hWi
    unfold logPart logMean
    rw [← Real.log_mul hA.ne' hB.ne']
    congr 1
    rw [hG, integral_exp_tilted, mul_div_cancel₀ _ hA.ne']
    rfl
  · refine boost_congr ?_
    rw [hG, tilted_tilted hp1]
    rfl

/-- The free energy at `Q + y² δ` for given marks of both fields. -/
theorem fresh_ae : ∀ᵐ p ∂(worldLaw c Q).prod (marksLaw c δ),
    logPart c (fun m => Q m + y ^ 2 • δ m) (p.1.1, fun v => p.1.2 v + y • p.2 v) =
        logPart c Q p.1 + logMean (gibbsAt c Q p.1 : Measure (Joint c k))
          (wick (treeCov c δ) y (field c p.2)) ∧
      gibbsAt c (fun m => Q m + y ^ 2 • δ m) (p.1.1, fun v => p.1.2 v + y • p.2 v) =
        boost (gibbsAt c Q p.1 : Measure (Joint c k)) (wick (treeCov c δ) y (field c p.2)) := by
  filter_upwards [fresh_tilt_ae c hQ hδ y] with p hp
  have hh :
      ham c (fun m => Q m + y ^ 2 • δ m) (fun v => p.1.2 v + y • p.2 v) =
        (fun s => ham c Q p.1.2 s + wick (treeCov c δ) y (field c p.2) s) := by
    funext s
    exact ham_add_wick c Q δ p.1.2 p.2 y s
  constructor
  · simpa only [logPart, hh] using hp.1
  · simpa only [gibbsAt, hh] using hp.2

theorem Phi_fresh : Phi c (fun m => Q m + y ^ 2 • δ m) =
    ∫ p, (logPart c Q p.1 + logMean (gibbsAt c Q p.1 : Measure (Joint c k))
      (wick (treeCov c δ) y (field c p.2))) ∂(worldLaw c Q).prod (marksLaw c δ) := by
  calc
    Phi c (fun m => Q m + y ^ 2 • δ m) =
        ∫ p, logPart c (fun m => Q m + y ^ 2 • δ m)
          (p.1.1, fun v => p.1.2 v + y • p.2 v)
          ∂(worldLaw c Q).prod (marksLaw c δ) :=
      integral_add_world c hQ hδ y _
        (logPart_integrable c (fun m => Q m + y ^ 2 • δ m)).aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [fresh_ae c hQ hδ y] with p hp
      exact hp.1

theorem replica_fresh {l : ℕ} {f : (Fin l → Joint c k) → ℝ} {K : ℝ} (hf : ∀ s, |f s| ≤ K) :
    ∫ s, f (fun b => s b) ∂replicaLaw c (fun m => Q m + y ^ 2 • δ m) =
      ∫ p, samples (boost (gibbsAt c Q p.1 : Measure (Joint c k))
        (wick (treeCov c δ) y (field c p.2)) : Measure (Joint c k)) l f
        ∂(worldLaw c Q).prod (marksLaw c δ) := by
  have hs := samples_family_measurable
    (gibbsAt c (fun m => Q m + y ^ 2 • δ m))
    (gibbsAt_measurable c (fun m => Q m + y ^ 2 • δ m)) l hf
  calc
    ∫ s, f (fun b => s b) ∂replicaLaw c (fun m => Q m + y ^ 2 • δ m) =
        ∫ z, samples
          (gibbsAt c (fun m => Q m + y ^ 2 • δ m) z : Measure (Joint c k)) l f
          ∂worldLaw c (fun m => Q m + y ^ 2 • δ m) :=
      replica_mean c (fun m => Q m + y ^ 2 • δ m) hf
    _ = ∫ p, samples
          (gibbsAt c (fun m => Q m + y ^ 2 • δ m)
            (p.1.1, fun v => p.1.2 v + y • p.2 v) : Measure (Joint c k)) l f
          ∂(worldLaw c Q).prod (marksLaw c δ) :=
      integral_add_world c hQ hδ y _ hs.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [fresh_ae c hQ hδ y] with p hp
      rw [hp.2]

theorem fluct_fresh (C : CascadeRecursion) (hc : 1 ≤ c.r) :
    ∫ p, |logPart c Q p.1 + logMean (gibbsAt c Q p.1 : Measure (Joint c k))
        (wick (treeCov c δ) y (field c p.2)) - Phi c (fun m => Q m + y ^ 2 • δ m)|
        ∂(worldLaw c Q).prod (marksLaw c δ) ≤ 2 * Real.log 2 / times c 0 := by
  have hm0 : AEStronglyMeasurable
      (fun z : World c k =>
        logPart c (fun m => Q m + y ^ 2 • δ m) z -
          Phi c (fun m => Q m + y ^ 2 • δ m))
      (worldLaw c (fun m => Q m + y ^ 2 • δ m)) :=
    (logPart_integrable c (fun m => Q m + y ^ 2 • δ m)).aestronglyMeasurable.sub
      aestronglyMeasurable_const
  have hm : AEStronglyMeasurable
      (fun z : World c k =>
        |logPart c (fun m => Q m + y ^ 2 • δ m) z -
          Phi c (fun m => Q m + y ^ 2 • δ m)|)
      (worldLaw c (fun m => Q m + y ^ 2 • δ m)) := by
    simpa only [Real.norm_eq_abs] using hm0.norm
  calc
    ∫ p, |logPart c Q p.1 + logMean (gibbsAt c Q p.1 : Measure (Joint c k))
          (wick (treeCov c δ) y (field c p.2)) -
          Phi c (fun m => Q m + y ^ 2 • δ m)|
          ∂(worldLaw c Q).prod (marksLaw c δ) =
        ∫ p, |logPart c (fun m => Q m + y ^ 2 • δ m)
          (p.1.1, fun v => p.1.2 v + y • p.2 v) -
          Phi c (fun m => Q m + y ^ 2 • δ m)|
          ∂(worldLaw c Q).prod (marksLaw c δ) := by
      apply integral_congr_ae
      filter_upwards [fresh_ae c hQ hδ y] with p hp
      rw [hp.1]
    _ = ∫ z, |logPart c (fun m => Q m + y ^ 2 • δ m) z -
          Phi c (fun m => Q m + y ^ 2 • δ m)|
          ∂worldLaw c (fun m => Q m + y ^ 2 • δ m) :=
      (integral_add_world c hQ hδ y _ hm).symm
    _ ≤ 2 * Real.log 2 / times c 0 :=
      logPart_fluct c C hc (fun m => Q m + y ^ 2 • δ m)

end SpinGlass.Aff
