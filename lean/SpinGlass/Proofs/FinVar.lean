module

public import SpinGlass.Proofs.FinCond
public import SpinGlass.Proofs.FinAe
public import SpinGlass.Proofs.FinWalk
public import SpinGlass.Proofs.FinNet

/-! The moments behind the variance formula. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

set_option maxHeartbeats 1000000

variable {β : ℝ} {μ : ProbabilityMeasure Level}

private theorem arr_measure_ext_aux (P Q : Measure Arr)
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ F : Arr → ℝ, Continuous F → ∫ r, F r ∂P = ∫ r, F r ∂Q) :
    P = Q := by
  exact MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    (fun F : BoundedContinuousFunction Arr ℝ => h F F.continuous)

private theorem meanField_diffuse_aux :
    diffuse (fun m => meanField (m + 1) m.succ_pos) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop k] with m hm
  intro x y
  change 1 / ((m + 1 : ℕ) : ℝ) ≤ ε
  have hkm : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (hm.trans (Nat.le_succ m))
  have hlt : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hk.trans_le hkm)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mpr
  nlinarith

/-- The limiting array is exchangeable. -/
theorem signed_relabel (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) (π : Equiv.Perm ℕ) :
    (signedLaw μ : Measure Arr).map (relabel π) = signedLaw μ := by
  let Ns : ℕ → Network := fun m => meanField (m + 1) m.succ_pos
  have hNs : diffuse Ns := meanField_diffuse_aux
  have hint (F : Arr → ℝ) (hF : Continuous F) :
      (∫ r, F (relabel π r) ∂(signedLaw μ : Measure Arr)) =
        ∫ r, F r ∂(signedLaw μ : Measure Arr) := by
    have hA := root_array C hβ hμ Ns hNs F hF
    have hB := root_array C hβ hμ Ns hNs
      (fun r => F (relabel π r)) (hF.comp (continuous_relabel π))
    have heq :
        (fun m => avg (Ns m) fun o =>
          arrayMean β (Ns m) ![o] fun R => F (relabel π (R 0))) =
        (fun m => avg (Ns m) fun o =>
          arrayMean β (Ns m) ![o] fun R => F (R 0)) := by
      funext m
      apply congrArg (avg (Ns m))
      funext o
      exact arrayMean_relabel β (Ns m) ![o] π (fun R => F (R 0))
    rw [heq] at hB
    exact tendsto_nhds_unique hB hA
  apply arr_measure_ext_aux
  intro F hF
  rw [integral_map (continuous_relabel π).measurable.aemeasurable
    hF.aestronglyMeasurable]
  exact hint F hF

private theorem continuous_magnitude_aux : Continuous magnitude := by
  unfold magnitude
  fun_prop

private theorem boundedBorel_coord_aux {I : Type*} (p : I)
    {f : Level → ℝ} (hf : boundedBorel f) :
    boundedBorel (fun r : I → Set.Icc (-1 : ℝ) 1 => f (magnitude (r p))) := by
  refine ⟨hf.1.comp
    (continuous_magnitude_aux.measurable.comp (measurable_pi_apply p)), ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  exact ⟨B, fun r => hB (magnitude (r p))⟩

private theorem signed_integral_relabel_aux (C : Cited) (hβ : 1 < β)
    (hμ : IsParisiMeasure β μ) (π : Equiv.Perm ℕ)
    {F : Arr → ℝ} (hF : Measurable F) :
    (∫ r, F (relabel π r) ∂(signedLaw μ : Measure Arr)) =
      ∫ r, F r ∂(signedLaw μ : Measure Arr) := by
  calc
    (∫ r, F (relabel π r) ∂(signedLaw μ : Measure Arr)) =
        ∫ r, F r ∂((signedLaw μ : Measure Arr).map (relabel π)) :=
      (integral_map (continuous_relabel π).measurable.aemeasurable
        hF.aestronglyMeasurable).symm
    _ = _ := by rw [signed_relabel C hβ hμ π]

private theorem marginal_integral_aux (C : Cited) (hβ : 1 < β)
    (hμ : IsParisiMeasure β μ) {f : Level → ℝ} (hf : Measurable f) :
    (∫ r, f (magnitude (r (rowPair 0))) ∂(signedLaw μ : Measure Arr)) =
      ∫ q, f q ∂(μ : Measure Level) := by
  calc
    (∫ r, f (magnitude (r (rowPair 0))) ∂(signedLaw μ : Measure Arr)) =
        ∫ q, f q ∂((signedLaw μ : Measure Arr).map
          (fun r => magnitude (r (rowPair 0)))) :=
      (integral_map
        (continuous_magnitude_aux.measurable.comp
          (measurable_pi_apply (rowPair 0))).aemeasurable
        hf.aestronglyMeasurable).symm
    _ = _ := by rw [marginal_law C hβ hμ]

set_option maxHeartbeats 1000000 in
private theorem second_moment_aux (C : Cited) (hβ : 1 < β)
    (hμ : IsParisiMeasure β μ) {f : Level → ℝ} (hf : boundedBorel f) :
    ∫ r, f (magnitude (r ⟨(0, 3), by norm_num⟩)) *
        f (magnitude (r ⟨(1, 2), by norm_num⟩))
      ∂(signedLaw μ : Measure Arr) =
        (∫ q, f q ^ 2 ∂(μ : Measure Level)) / 3 +
          2 / 3 * (∫ q, f q ∂(μ : Measure Level)) ^ 2 := by
  let p12 : Pair := ⟨(1, 2), by norm_num⟩
  let A : ℝ := ∫ q, f q ∂(μ : Measure Level)
  let B : ℝ := ∫ q, f q ^ 2 ∂(μ : Measure Level)
  let T : ℝ :=
    ∫ r, f (magnitude (r (rowPair 0))) * f (magnitude (r (rowPair 1)))
      ∂(signedLaw μ : Measure Arr)
  have h01 : Measurable (fun r : Arr => f (magnitude (r (rowPair 0)))) :=
    (boundedBorel_coord_aux (rowPair 0) hf).1
  have h02 : Measurable (fun r : Arr => f (magnitude (r (rowPair 1)))) :=
    (boundedBorel_coord_aux (rowPair 1) hf).1
  have h12 : Measurable (fun r : Arr => f (magnitude (r p12))) :=
    (boundedBorel_coord_aux p12 hf).1
  have h01mean :
      (∫ r, f (magnitude (r (rowPair 0))) ∂(signedLaw μ : Measure Arr)) = A :=
    marginal_integral_aux C hβ hμ hf.1
  have h12mean :
      (∫ r, f (magnitude (r p12)) ∂(signedLaw μ : Measure Arr)) = A := by
    have hr := signed_integral_relabel_aux C hβ hμ (Equiv.swap 0 2) h12
    have he :
        (∫ r, f (magnitude (r p12)) ∂(signedLaw μ : Measure Arr)) =
          ∫ r, f (magnitude (r (rowPair 0))) ∂(signedLaw μ : Measure Arr) := by
      simpa [p12, relabel, rowPair, Equiv.swap_apply_def] using hr.symm
    exact he.trans h01mean
  have hcross1 :
      (∫ r, f (magnitude (r p12)) * f (magnitude (r (rowPair 0)))
        ∂(signedLaw μ : Measure Arr)) = T := by
    have hr := signed_integral_relabel_aux C hβ hμ (Equiv.swap 0 1) (h12.mul h01)
    have hr' :
        (∫ r, f (magnitude (r (rowPair 1))) * f (magnitude (r (rowPair 0)))
          ∂(signedLaw μ : Measure Arr)) =
        ∫ r, f (magnitude (r p12)) * f (magnitude (r (rowPair 0)))
          ∂(signedLaw μ : Measure Arr) := by
      simpa [p12, relabel, rowPair, Equiv.swap_apply_def] using hr
    calc
      _ = ∫ r, f (magnitude (r (rowPair 1))) * f (magnitude (r (rowPair 0)))
          ∂(signedLaw μ : Measure Arr) := hr'.symm
      _ = T := by
        apply integral_congr_ae
        exact Eventually.of_forall fun r => mul_comm _ _
  have hcross2 :
      (∫ r, f (magnitude (r p12)) * f (magnitude (r (rowPair 1)))
        ∂(signedLaw μ : Measure Arr)) = T := by
    have hr := signed_integral_relabel_aux C hβ hμ (Equiv.swap 0 2) (h12.mul h02)
    simpa [T, p12, relabel, rowPair, Equiv.swap_apply_def] using hr.symm
  have hdiag :
      (∫ r, f (magnitude (r (rowPair 0))) * f (magnitude (r (rowPair 0)))
        ∂(signedLaw μ : Measure Arr)) = B := by
    simpa [B, pow_two] using
      (marginal_integral_aux C hβ hμ (hf.1.mul hf.1))
  let k01 : {p : Pair // p.1.2 < 2} :=
    ⟨rowPair 0, by norm_num [rowPair]⟩
  have h2 := (signed_identities C hβ hμ).1 2 (by norm_num)
    (fun r => f (magnitude (r k01))) f
    (boundedBorel_coord_aux k01 hf) hf
  have h2' :
      T = (1 / 2 : ℝ) *
          ((∫ r, f (magnitude (r (rowPair 0))) ∂(signedLaw μ : Measure Arr)) * A) +
        (1 / 2 : ℝ) *
          (∫ r, f (magnitude (r (rowPair 0))) * f (magnitude (r (rowPair 0)))
            ∂(signedLaw μ : Measure Arr)) := by
    simpa [T, A, k01, past, Finset.sum_range_succ] using h2
  rw [h01mean, hdiag] at h2'
  let k12 : {p : Pair // p.1.2 < 3} :=
    ⟨p12, by norm_num [p12]⟩
  have h3 := (signed_identities C hβ hμ).1 3 (by norm_num)
    (fun r => f (magnitude (r k12))) f
    (boundedBorel_coord_aux k12 hf) hf
  have h3' :
      (∫ r, f (magnitude (r p12)) * f (magnitude (r ⟨(0, 3), by norm_num⟩))
        ∂(signedLaw μ : Measure Arr)) =
        (1 / 3 : ℝ) *
          ((∫ r, f (magnitude (r p12)) ∂(signedLaw μ : Measure Arr)) * A) +
        (1 / 3 : ℝ) *
          ((∫ r, f (magnitude (r p12)) * f (magnitude (r (rowPair 0)))
              ∂(signedLaw μ : Measure Arr)) +
            (∫ r, f (magnitude (r p12)) * f (magnitude (r (rowPair 1)))
              ∂(signedLaw μ : Measure Arr))) := by
    simpa [A, k12, p12, past, rowPair, Finset.sum_range_succ] using h3
  rw [h12mean, hcross1, hcross2] at h3'
  calc
    _ = ∫ r, f (magnitude (r p12)) * f (magnitude (r ⟨(0, 3), by norm_num⟩))
        ∂(signedLaw μ : Measure Arr) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun r => mul_comm _ _
    _ = B / 3 + 2 / 3 * A ^ 2 := by
      nlinarith [h2', h3']

/-- Two disjoint pairs of replicas. -/
theorem second_moment (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) {f : Level → ℝ}
    (hf : boundedBorel f) :
    ∫ r, f (magnitude (r ⟨(0, 3), by norm_num⟩)) * f (magnitude (r ⟨(1, 2), by norm_num⟩))
      ∂(signedLaw μ : Measure Arr) =
        (∫ q, f q ^ 2 ∂(μ : Measure Level)) / 3 + 2 / 3 * (∫ q, f q ∂(μ : Measure Level)) ^ 2 := by
  exact second_moment_aux C hβ hμ hf

private theorem measurable_gibbsLaw_aux (β : ℝ) (N : Network)
    (hG : Measurable (fun g : Noise N => (gibbsLaw β N g : Measure (Spin N)))) :
    Measurable (gibbsLaw β N) := by
  first
  | exact hG.subtype_mk
  | exact hG.subtype_mk (fun g => (gibbsLaw β N g).property)

private theorem site_array_realization_aux (β : ℝ) (N : Network) (o : Site N) :
    ∃ P : ProbabilityMeasure Arr, ∀ F : Arr → ℝ, boundedBorel F →
      (∫ r, F r ∂(P : Measure Arr)) =
        arrayMean β N ![o] (fun R => F (R 0)) := by
  classical
  have hG : Measurable (fun g : Noise N => (gibbsLaw β N g : Measure (Spin N))) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    change Measurable (fun g : Noise N =>
      (∑ σ : Spin N, ENNReal.ofReal (gibbs β N g σ) • Measure.dirac σ) s)
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun σ _ =>
      ((continuous_gibbs β N σ).measurable.ennreal_ofReal).mul measurable_const
  have hGP : Measurable (gibbsLaw β N) := measurable_gibbsLaw_aux β N hG
  have hrep : Measurable (fun g : Noise N =>
      (replicas β N g : Measure (ℕ → Spin N))) :=
    measurable_iid hGP
  let κ : Kernel (Noise N) (ℕ → Spin N) :=
    { toFun := fun g => (replicas β N g : Measure (ℕ → Spin N))
      measurable' := hrep }
  letI : IsMarkovKernel κ := ⟨fun g => by
    change IsProbabilityMeasure (replicas β N g : Measure (ℕ → Spin N))
    infer_instance⟩
  let M : Measure (Noise N × (ℕ → Spin N)) := (noiseLaw N) ⊗ₘ κ
  letI : IsProbabilityMeasure M := by
    dsimp [M]
    infer_instance
  let L : Noise N × (ℕ → Spin N) → Arr := fun z => localArray N o z.2
  have hL : Measurable L := (measurable_localArray N o).comp measurable_snd
  have hPprob : IsProbabilityMeasure (M.map L) := by
    constructor
    rw [Measure.map_apply hL MeasurableSet.univ]
    simp
  refine ⟨⟨M.map L, hPprob⟩, ?_⟩
  intro F hF
  obtain ⟨B, hB⟩ := hF.2
  have hi : Integrable (fun z : Noise N × (ℕ → Spin N) => F (L z)) M := by
    refine (integrable_const B).mono' (hF.1.comp hL).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hB (L z)
  change (∫ r, F r ∂(M.map L)) = _
  rw [integral_map hL.aemeasurable hF.1.aestronglyMeasurable]
  change (∫ z, F (L z) ∂((noiseLaw N) ⊗ₘ κ)) = _
  rw [Measure.integral_compProd hi]
  rfl

private theorem weighted_array_realization_aux (β : ℝ) (N : Network)
    (w : Site N → ℝ) (h0 : ∀ o, 0 ≤ w o) (h1 : ∑ o, w o = 1) :
    ∃ P : ProbabilityMeasure Arr, ∀ F : Arr → ℝ, boundedBorel F →
      (∫ r, F r ∂(P : Measure Arr)) =
        ∑ o, w o * arrayMean β N ![o] (fun R => F (R 0)) := by
  classical
  choose P hP using (fun o => site_array_realization_aux β N o)
  let M : Measure Arr := ∑ o : Site N, ENNReal.ofReal (w o) • (P o : Measure Arr)
  have hM : IsProbabilityMeasure M := by
    constructor
    change (∑ o : Site N, ENNReal.ofReal (w o) • (P o : Measure Arr)) Set.univ = 1
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun o _ => h0 o), h1, ENNReal.ofReal_one]
  refine ⟨⟨M, hM⟩, ?_⟩
  intro F hF
  obtain ⟨B, hB⟩ := hF.2
  have hi (o : Site N) :
      Integrable F (ENNReal.ofReal (w o) • (P o : Measure Arr)) := by
    have hFi : Integrable F (P o : Measure Arr) := by
      refine (integrable_const B).mono' hF.1.aestronglyMeasurable ?_
      exact Eventually.of_forall fun r => by
        simpa only [Real.norm_eq_abs] using hB r
    exact hFi.smul_measure (by simp)
  change (∫ r, F r ∂(∑ o : Site N,
    ENNReal.ofReal (w o) • (P o : Measure Arr))) = _
  rw [integral_finsetSum_measure (fun o _ => hi o)]
  apply Finset.sum_congr rfl
  intro o _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (h0 o), smul_eq_mul, hP o F hF]

private theorem weighted_array_ae_limit_aux (β : ℝ) (N : ℕ → Network)
    (w : ∀ m, Site (N m) → ℝ) (h0 : ∀ m o, 0 ≤ w m o)
    (h1 : ∀ m, ∑ o, w m o = 1)
    (Q : Measure Arr) [IsProbabilityMeasure Q]
    (h : ∀ F : Arr → ℝ, Continuous F →
      Tendsto (fun m => ∑ o, w m o * arrayMean β (N m) ![o] (fun R => F (R 0)))
        atTop (𝓝 (∫ r, F r ∂Q)))
    {F : Arr → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ r, |F r| ≤ B) (hc : ∀ᵐ r ∂Q, ContinuousAt F r) :
    Tendsto (fun m => ∑ o, w m o * arrayMean β (N m) ![o] (fun R => F (R 0)))
      atTop (𝓝 (∫ r, F r ∂Q)) := by
  classical
  letI : MetricSpace Arr := TopologicalSpace.metrizableSpaceMetric Arr
  choose P hP using
    (fun m => weighted_array_realization_aux β (N m) (w m) (h0 m) (h1 m))
  have hcont : ∀ G : Arr → ℝ, Continuous G →
      Tendsto (fun m => ∫ r, G r ∂(P m : Measure Arr))
        atTop (𝓝 (∫ r, G r ∂Q)) := by
    intro G hG
    obtain ⟨D, hD⟩ := (isCompact_range hG.abs).bddAbove
    have hbG : boundedBorel G :=
      ⟨hG.measurable, ⟨D, fun r => hD ⟨r, rfl⟩⟩⟩
    have he :
        (fun m => ∫ r, G r ∂(P m : Measure Arr)) =
          (fun m => ∑ o, w m o *
            arrayMean β (N m) ![o] (fun R => G (R 0))) :=
      funext fun m => hP m G hbG
    rw [he]
    exact h G hG
  have hlim := ae_continuous_limit
    (fun m => (P m : Measure Arr)) Q hcont hF hB hc
  have he :
      (fun m => ∫ r, F r ∂(P m : Measure Arr)) =
        (fun m => ∑ o, w m o *
          arrayMean β (N m) ![o] (fun R => F (R 0))) :=
    funext fun m => hP m F ⟨hF, ⟨B, hB⟩⟩
  rw [he] at hlim
  exact hlim

private theorem signed_pair_marginals_aux (C : Cited) (hβ : 1 < β)
    (hμ : IsParisiMeasure β μ) :
    (signedLaw μ : Measure Arr).map
        (fun r => magnitude (r ⟨(0, 3), by norm_num⟩)) =
      (μ : Measure Level) ∧
    (signedLaw μ : Measure Arr).map
        (fun r => magnitude (r ⟨(1, 2), by norm_num⟩)) =
      (μ : Measure Level) := by
  have hm : Measurable (fun r : Arr => magnitude (r (rowPair 0))) :=
    continuous_magnitude_aux.measurable.comp (measurable_pi_apply (rowPair 0))
  constructor
  · have hh := congrArg
      (fun M : Measure Arr => M.map (fun r => magnitude (r (rowPair 0))))
      (signed_relabel C hβ hμ (Equiv.swap 1 3))
    rw [Measure.map_map hm (continuous_relabel (Equiv.swap 1 3)).measurable] at hh
    rw [marginal_law C hβ hμ] at hh
    simpa [Function.comp_def, relabel, rowPair, Equiv.swap_apply_def] using hh
  · have hh := congrArg
      (fun M : Measure Arr => M.map (fun r => magnitude (r (rowPair 0))))
      (signed_relabel C hβ hμ (Equiv.swap 0 2))
    rw [Measure.map_map hm (continuous_relabel (Equiv.swap 0 2)).measurable] at hh
    rw [marginal_law C hβ hμ] at hh
    simpa [Function.comp_def, relabel, rowPair, Equiv.swap_apply_def] using hh

private theorem ae_continuous_coord_aux {f : ℝ → ℝ} (hf : VarianceTest μ f)
    (p : Pair)
    (hp : (signedLaw μ : Measure Arr).map (fun r => magnitude (r p)) =
      (μ : Measure Level)) :
    ∀ᵐ r ∂(signedLaw μ : Measure Arr),
      ContinuousAt (fun r : Arr => f |(r p : ℝ)|) r := by
  let u : Arr → Level := fun r => magnitude (r p)
  have hu : Continuous u :=
    continuous_magnitude_aux.comp (continuous_apply p)
  have hp' : (signedLaw μ : Measure Arr).map u = (μ : Measure Level) := hp
  have hq :
      ∀ᵐ q : Level ∂((signedLaw μ : Measure Arr).map u),
        ContinuousWithinAt f (Set.Icc 0 1) (q : ℝ) := by
    rw [hp']
    exact hf.2.2
  have ha := ae_of_ae_map hu.measurable.aemeasurable hq
  filter_upwards [ha] with r hr
  have ht :
      Tendsto (fun t : Arr => (u t : ℝ)) (𝓝 r)
        (𝓝[Set.Icc (0 : ℝ) 1] (u r : ℝ)) := by
    exact tendsto_inf.2
      ⟨(continuous_subtype_val.comp hu).continuousAt,
        tendsto_principal.2 (Eventually.of_forall fun t => (u t).property)⟩
  exact Filter.Tendsto.comp hr ht

set_option maxHeartbeats 1000000 in
private theorem pairMean_array_aux (β : ℝ) (N : Network)
    (f : ℝ → ℝ) (o : Site N) :
    (∫ g, pairMean β N f o g ∂noiseLaw N) =
        arrayMean β N ![o] (fun R => f |(R 0 (rowPair 0) : ℝ)|) ∧
    (∫ g, pairMean β N f o g ^ 2 ∂noiseLaw N) =
        arrayMean β N ![o] (fun R =>
          f |(R 0 ⟨(0, 3), by norm_num⟩ : ℝ)| *
            f |(R 0 ⟨(1, 2), by norm_num⟩ : ℝ)|) := by
  classical
  let φ2 : Fin 2 ↪ ℕ :=
    ⟨fun i => i.val, fun i j hij => Fin.ext hij⟩
  have hφ20 : φ2 (0 : Fin 2) = 0 := by rfl
  have hφ21 : φ2 (1 : Fin 2) = 1 := by rfl
  let e2 : (Fin 2 → Spin N) ≃ Spin N × Spin N :=
    { toFun := fun ρ => (ρ 0, ρ 1)
      invFun := fun z => ![z.1, z.2]
      left_inv := by
        intro ρ
        funext i
        fin_cases i <;> rfl
      right_inv := by
        intro z
        rfl }
  have htwo (g : Noise N) :
      (∫ σ, f |siteOverlap N o (σ 0) (σ 1)|
        ∂(replicas β N g : Measure (ℕ → Spin N))) =
      pairMean β N f o g := by
    calc
      _ = ∑ ρ : Fin 2 → Spin N,
          gibbsN β N g ρ * f |siteOverlap N o (ρ 0) (ρ 1)| := by
        simpa only [hφ20, hφ21] using
          (replicas_mean β N g φ2
            (fun ρ => f |siteOverlap N o (ρ 0) (ρ 1)|))
      _ = ∑ ρ : Fin 2 → Spin N,
          gibbs β N g (ρ 0) * gibbs β N g (ρ 1) *
            f |siteOverlap N o (ρ 0) (ρ 1)| := by
        simp only [gibbsN, Fin.prod_univ_two]
      _ = ∑ z : Spin N × Spin N,
          gibbs β N g z.1 * gibbs β N g z.2 *
            f |siteOverlap N o z.1 z.2| := by
        exact e2.sum_comp (fun z : Spin N × Spin N =>
          gibbs β N g z.1 * gibbs β N g z.2 *
            f |siteOverlap N o z.1 z.2|)
      _ = pairMean β N f o g := by
        simp only [Fintype.sum_prod_type, pairMean]
  let φ4 : Fin 4 ↪ ℕ :=
    ⟨fun i => i.val, fun i j hij => Fin.ext hij⟩
  have hφ40 : φ4 (0 : Fin 4) = 0 := by rfl
  have hφ41 : φ4 (1 : Fin 4) = 1 := by rfl
  have hφ42 : φ4 (2 : Fin 4) = 2 := by rfl
  have hφ43 : φ4 (3 : Fin 4) = 3 := by rfl
  let e4 : (Fin 4 → Spin N) ≃ (Spin N × Spin N) × (Spin N × Spin N) :=
    { toFun := fun ρ => ((ρ 0, ρ 3), (ρ 1, ρ 2))
      invFun := fun z => ![z.1.1, z.2.1, z.2.2, z.1.2]
      left_inv := by
        intro ρ
        funext i
        fin_cases i <;> rfl
      right_inv := by
        intro z
        rfl }
  let H (g : Noise N) (σ τ : Spin N) : ℝ :=
    gibbs β N g σ * gibbs β N g τ * f |siteOverlap N o σ τ|
  have hfour (g : Noise N) :
      (∫ σ, f |siteOverlap N o (σ 0) (σ 3)| *
          f |siteOverlap N o (σ 1) (σ 2)|
        ∂(replicas β N g : Measure (ℕ → Spin N))) =
      pairMean β N f o g ^ 2 := by
    calc
      _ = ∑ ρ : Fin 4 → Spin N,
          gibbsN β N g ρ *
            (f |siteOverlap N o (ρ 0) (ρ 3)| *
              f |siteOverlap N o (ρ 1) (ρ 2)|) := by
        simpa only [hφ40, hφ41, hφ42, hφ43] using
          (replicas_mean β N g φ4
            (fun ρ => f |siteOverlap N o (ρ 0) (ρ 3)| *
              f |siteOverlap N o (ρ 1) (ρ 2)|))
      _ = ∑ ρ : Fin 4 → Spin N,
          H g (ρ 0) (ρ 3) * H g (ρ 1) (ρ 2) := by
        apply Finset.sum_congr rfl
        intro ρ _
        simp [gibbsN, Fin.prod_univ_succ, H] <;> ring
      _ = ∑ z : (Spin N × Spin N) × (Spin N × Spin N),
          H g z.1.1 z.1.2 * H g z.2.1 z.2.2 := by
        exact e4.sum_comp
          (fun z : (Spin N × Spin N) × (Spin N × Spin N) =>
            H g z.1.1 z.1.2 * H g z.2.1 z.2.2)
      _ = (∑ σ : Spin N, ∑ τ : Spin N, H g σ τ) ^ 2 := by
        calc
          _ = (∑ z : Spin N × Spin N, H g z.1 z.2) *
              (∑ z : Spin N × Spin N, H g z.1 z.2) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro z _
            rw [Finset.mul_sum]
          _ = _ := by
            simp only [Fintype.sum_prod_type, pow_two]
      _ = pairMean β N f o g ^ 2 := rfl
  constructor
  · symm
    unfold arrayMean
    apply integral_congr_ae
    exact Eventually.of_forall fun g => by
      simpa [localArray, rowPair] using htwo g
  · symm
    unfold arrayMean
    apply integral_congr_ae
    exact Eventually.of_forall fun g => by
      simpa [localArray] using hfour g

private theorem pair_moments_aux (C : Cited) (hβ : 1 < β)
    (hμ : IsParisiMeasure β μ) (N : ℕ → Network)
    (w : ∀ m, Site (N m) → ℝ) (h0 : ∀ m o, 0 ≤ w m o)
    (h1 : ∀ m, ∑ o, w m o = 1)
    (h : ∀ F : Arr → ℝ, Continuous F →
      Tendsto (fun m => ∑ o, w m o * arrayMean β (N m) ![o] fun R => F (R 0)) atTop
        (𝓝 (∫ r, F r ∂(signedLaw μ : Measure Arr))))
    (f : ℝ → ℝ) (hf : VarianceTest μ f) :
    Tendsto (fun m => ∑ o, w m o * ∫ g, pairMean β (N m) f o g ∂noiseLaw (N m)) atTop
      (𝓝 (∫ q, f q ∂(μ : Measure Level))) ∧
    Tendsto (fun m => ∑ o, w m o * ∫ g, pairMean β (N m) f o g ^ 2 ∂noiseLaw (N m)) atTop
      (𝓝 ((∫ q, f q ^ 2 ∂(μ : Measure Level)) / 3 +
        2 / 3 * (∫ q, f q ∂(μ : Measure Level)) ^ 2)) := by
  classical
  obtain ⟨B, hB⟩ := hf.2.1
  have hB0 : 0 ≤ B := (abs_nonneg (f 0)).trans (hB 0)
  have hfLevel : boundedBorel (fun q : Level => f q) :=
    ⟨hf.1.comp measurable_subtype_coe, ⟨B, fun q => hB q⟩⟩
  have hmeas (p : Pair) : Measurable (fun r : Arr => f |(r p : ℝ)|) :=
    hf.1.comp ((measurable_subtype_coe.comp (measurable_pi_apply p)).abs)
  have hmarg := signed_pair_marginals_aux C hβ hμ
  have hc01 := ae_continuous_coord_aux hf (rowPair 0) (marginal_law C hβ hμ)
  have hc03 := ae_continuous_coord_aux hf ⟨(0, 3), by norm_num⟩ hmarg.1
  have hc12 := ae_continuous_coord_aux hf ⟨(1, 2), by norm_num⟩ hmarg.2
  have hc4 :
      ∀ᵐ r ∂(signedLaw μ : Measure Arr),
        ContinuousAt (fun r : Arr =>
          f |(r ⟨(0, 3), by norm_num⟩ : ℝ)| *
            f |(r ⟨(1, 2), by norm_num⟩ : ℝ)|) r := by
    filter_upwards [hc03, hc12] with r h03 h12
    exact h03.mul h12
  have hbound1 : ∀ r : Arr, |f (|(r (rowPair 0) : ℝ)|)| ≤ B :=
    fun r => hB _
  have hbound4 : ∀ r : Arr,
      |f (|(r ⟨(0, 3), by norm_num⟩ : ℝ)|) *
        f (|(r ⟨(1, 2), by norm_num⟩ : ℝ)|)| ≤ B * B := by
    intro r
    rw [abs_mul]
    exact mul_le_mul (hB _) (hB _) (abs_nonneg _) hB0
  have hlim1 := weighted_array_ae_limit_aux β N w h0 h1
    (signedLaw μ : Measure Arr) h (hmeas (rowPair 0)) hbound1 hc01
  have hlim4 := weighted_array_ae_limit_aux β N w h0 h1
    (signedLaw μ : Measure Arr) h
    ((hmeas ⟨(0, 3), by norm_num⟩).mul (hmeas ⟨(1, 2), by norm_num⟩))
    hbound4 hc4
  simp only [Pi.mul_apply] at hlim4
  have hmean :
      (∫ r, f |(r (rowPair 0) : ℝ)| ∂(signedLaw μ : Measure Arr)) =
        ∫ q, f q ∂(μ : Measure Level) :=
    marginal_integral_aux C hβ hμ hfLevel.1
  have hsecond :
      (∫ r, f |(r ⟨(0, 3), by norm_num⟩ : ℝ)| *
          f |(r ⟨(1, 2), by norm_num⟩ : ℝ)|
        ∂(signedLaw μ : Measure Arr)) =
        (∫ q, f q ^ 2 ∂(μ : Measure Level)) / 3 +
          2 / 3 * (∫ q, f q ∂(μ : Measure Level)) ^ 2 :=
    second_moment C hβ hμ hfLevel
  rw [hmean] at hlim1
  rw [hsecond] at hlim4
  have he1 :
      (fun m => ∑ o, w m o * ∫ g, pairMean β (N m) f o g ∂noiseLaw (N m)) =
        (fun m => ∑ o, w m o * arrayMean β (N m) ![o]
          (fun R => f |(R 0 (rowPair 0) : ℝ)|)) := by
    funext m
    apply Finset.sum_congr rfl
    intro o _
    rw [(pairMean_array_aux β (N m) f o).1]
  have he4 :
      (fun m => ∑ o, w m o * ∫ g, pairMean β (N m) f o g ^ 2 ∂noiseLaw (N m)) =
        (fun m => ∑ o, w m o * arrayMean β (N m) ![o]
          (fun R => f |(R 0 ⟨(0, 3), by norm_num⟩ : ℝ)| *
            f |(R 0 ⟨(1, 2), by norm_num⟩ : ℝ)|)) := by
    funext m
    apply Finset.sum_congr rfl
    intro o _
    rw [(pairMean_array_aux β (N m) f o).2]
  rw [← he1] at hlim1
  rw [← he4] at hlim4
  exact ⟨hlim1, hlim4⟩

/-- The mean of `⟨f(|R¹²|)⟩` and of its square, for a random site with weights `w`. -/
theorem pair_moments (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) (N : ℕ → Network)
    (w : ∀ m, Site (N m) → ℝ) (h0 : ∀ m o, 0 ≤ w m o) (h1 : ∀ m, ∑ o, w m o = 1)
    (h : ∀ F : Arr → ℝ, Continuous F →
      Tendsto (fun m => ∑ o, w m o * arrayMean β (N m) ![o] fun R => F (R 0)) atTop
        (𝓝 (∫ r, F r ∂(signedLaw μ : Measure Arr))))
    (f : ℝ → ℝ) (hf : VarianceTest μ f) :
    Tendsto (fun m => ∑ o, w m o * ∫ g, pairMean β (N m) f o g ∂noiseLaw (N m)) atTop
      (𝓝 (∫ q, f q ∂(μ : Measure Level))) ∧
    Tendsto (fun m => ∑ o, w m o * ∫ g, pairMean β (N m) f o g ^ 2 ∂noiseLaw (N m)) atTop
      (𝓝 ((∫ q, f q ^ 2 ∂(μ : Measure Level)) / 3 +
        2 / 3 * (∫ q, f q ∂(μ : Measure Level)) ^ 2)) := by
  exact pair_moments_aux C hβ hμ N w h0 h1 h f hf

private theorem continuous_pairMean_aux (β : ℝ) (N : Network)
    (f : ℝ → ℝ) (x : Site N) :
    Continuous (pairMean β N f x) := by
  classical
  unfold pairMean
  exact continuous_finset_sum _ fun σ _ =>
    continuous_finset_sum _ fun τ _ =>
      ((continuous_gibbs β N σ).mul (continuous_gibbs β N τ)).mul continuous_const

private theorem continuous_pairMean_joint_aux (β : ℝ) (N : Network)
    (f : ℝ → ℝ) :
    Continuous (fun z : Site N × Noise N => pairMean β N f z.1 z.2) := by
  classical
  unfold pairMean
  refine continuous_finset_sum _ fun σ _ => ?_
  refine continuous_finset_sum _ fun τ _ => ?_
  have hc : Continuous (fun o : Site N => f |siteOverlap N o σ τ|) :=
    continuous_of_discreteTopology
  exact (((continuous_gibbs β N σ).comp continuous_snd).mul
    ((continuous_gibbs β N τ).comp continuous_snd)).mul
      (hc.comp continuous_fst)

private theorem abs_pairMean_le_aux (β : ℝ) (N : Network)
    {f : ℝ → ℝ} {B : ℝ} (hB : ∀ q, |f q| ≤ B)
    (x : Site N) (g : Noise N) :
    |pairMean β N f x g| ≤ B := by
  classical
  calc
    |pairMean β N f x g| ≤
        ∑ σ : Spin N, ∑ τ : Spin N,
          |gibbs β N g σ * gibbs β N g τ * f (|siteOverlap N x σ τ|)| := by
      unfold pairMean
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun σ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : Spin N, ∑ τ : Spin N,
        gibbs β N g σ * gibbs β N g τ * B := by
      apply Finset.sum_le_sum
      intro σ _
      apply Finset.sum_le_sum
      intro τ _
      have hpos : 0 ≤ gibbs β N g σ * gibbs β N g τ :=
        mul_nonneg (gibbs_nonneg β N g σ) (gibbs_nonneg β N g τ)
      rw [abs_mul, abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left (hB _) hpos
    _ = (∑ σ : Spin N, gibbs β N g σ) *
        ((∑ τ : Spin N, gibbs β N g τ) * B) := by
      calc
        _ = ∑ σ : Spin N,
            gibbs β N g σ * ((∑ τ : Spin N, gibbs β N g τ) * B) := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro τ _
          exact mul_assoc _ _ _
        _ = _ := by
          symm
          exact Finset.sum_mul _ _ _
    _ = B := by
      simp only [gibbs_sum, one_mul]

private theorem pairMean_memLp_aux (β : ℝ) (N : Network)
    {f : ℝ → ℝ} {B : ℝ} (hB : ∀ q, |f q| ≤ B) (x : Site N) :
    MemLp (pairMean β N f x) 2 (noiseLaw N) := by
  refine MemLp.of_bound (continuous_pairMean_aux β N f x).aestronglyMeasurable B ?_
  exact Eventually.of_forall fun g => by
    simpa only [Real.norm_eq_abs] using abs_pairMean_le_aux β N hB x g

private theorem rootLaw_probability_aux (N : Network) :
    IsProbabilityMeasure (rootLaw N) := by
  constructor
  have hn : (N.n : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast N.positive.ne'
  calc
    rootLaw N Set.univ = (N.n : ℝ≥0∞)⁻¹ * (N.n : ℝ≥0∞) := by
      simp [rootLaw, Site, smul_eq_mul]
    _ = 1 := ENNReal.inv_mul_cancel hn (by simp)

private theorem integral_rootLaw_aux (N : Network) (v : Site N → ℝ) :
    (∫ o, v o ∂rootLaw N) = avg N v := by
  simp [rootLaw, integral_smul_measure, integral_count, avg, div_eq_mul_inv,
    smul_eq_mul, mul_comm]

theorem variance_rooted (β : ℝ) (N : Network) {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ q, |f q| ≤ B) :
    variance (fun z : Site N × Noise N => pairMean β N f z.1 z.2) ((rootLaw N).prod (noiseLaw N)) =
      (avg N fun o => ∫ g, pairMean β N f o g ^ 2 ∂noiseLaw N) -
        (avg N fun o => ∫ g, pairMean β N f o g ∂noiseLaw N) ^ 2 := by
  letI : IsProbabilityMeasure (rootLaw N) := rootLaw_probability_aux N
  have hc := continuous_pairMean_joint_aux β N f
  have hbound : ∀ z : Site N × Noise N, ‖pairMean β N f z.1 z.2‖ ≤ B := by
    intro z
    simpa only [Real.norm_eq_abs] using abs_pairMean_le_aux β N hB z.1 z.2
  have hm : MemLp (fun z : Site N × Noise N => pairMean β N f z.1 z.2) 2
      ((rootLaw N).prod (noiseLaw N)) :=
    MemLp.of_bound hc.aestronglyMeasurable B (Eventually.of_forall hbound)
  have hi : Integrable (fun z : Site N × Noise N => pairMean β N f z.1 z.2)
      ((rootLaw N).prod (noiseLaw N)) := by
    exact (integrable_const B).mono' hc.aestronglyMeasurable
      (Eventually.of_forall hbound)
  have hi2 : Integrable (fun z : Site N × Noise N => pairMean β N f z.1 z.2 ^ 2)
      ((rootLaw N).prod (noiseLaw N)) := by
    refine (integrable_const (B ^ 2)).mono' (hc.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_pairMean_le_aux β N hB z.1 z.2) 2
  calc
    variance (fun z : Site N × Noise N => pairMean β N f z.1 z.2)
        ((rootLaw N).prod (noiseLaw N)) =
        (∫ z : Site N × Noise N, pairMean β N f z.1 z.2 ^ 2
          ∂((rootLaw N).prod (noiseLaw N))) -
        (∫ z : Site N × Noise N, pairMean β N f z.1 z.2
          ∂((rootLaw N).prod (noiseLaw N))) ^ 2 := by
      simpa only [Pi.pow_apply] using variance_eq_sub hm
    _ = (∫ o, ∫ g, pairMean β N f o g ^ 2 ∂noiseLaw N ∂rootLaw N) -
        (∫ o, ∫ g, pairMean β N f o g ∂noiseLaw N ∂rootLaw N) ^ 2 := by
      rw [integral_prod _ hi2, integral_prod _ hi]
    _ = (avg N fun o => ∫ g, pairMean β N f o g ^ 2 ∂noiseLaw N) -
        (avg N fun o => ∫ g, pairMean β N f o g ∂noiseLaw N) ^ 2 := by
      rw [integral_rootLaw_aux, integral_rootLaw_aux]

theorem variance_fixed (β : ℝ) (N : Network) {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ q, |f q| ≤ B) (x : Site N) :
    variance (pairMean β N f x) (noiseLaw N) =
      (∫ g, pairMean β N f x g ^ 2 ∂noiseLaw N) - (∫ g, pairMean β N f x g ∂noiseLaw N) ^ 2 := by
  simpa only [Pi.pow_apply] using
    variance_eq_sub (pairMean_memLp_aux β N hB x)

end SpinGlass
