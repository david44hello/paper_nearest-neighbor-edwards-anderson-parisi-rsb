-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimFinite
public import SpinGlass.Proofs.LimSwap
public import SpinGlass.Proofs.LimInfinite
public import SpinGlass.Proofs.LimWeak

/-! The cavity formula in the limit. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {N : ℕ → Network} {K : ℕ → ProbabilityMeasure Arr} {L : ProbabilityMeasure Arr}

/-- The entries of a local array, on the diagonal too. -/
theorem entry_local (N : Network) (o : Site N) (σ : ℕ → Spin N) (i j : ℕ) :
    entry (localArray N o σ) i j = siteOverlap N o (σ i) (σ j) := by
  have hs : ∀ τ τ' : Spin N, siteOverlap N o τ τ' = siteOverlap N o τ' τ := fun τ τ' =>
    Finset.sum_congr rfl fun y _ => by ring
  unfold entry
  rcases lt_trichotomy i j with h | h | h
  · rw [dite_eq_left h]; rfl
  · subst h
    rw [dite_eq_right (lt_irrefl _), dite_eq_right (lt_irrefl _), ← N.row o]
    exact Finset.sum_congr rfl fun y _ => by rw [signVal_sq, mul_one]
  · rw [dite_eq_right h.not_gt, dite_eq_left h, hs]; rfl

/-- The labels as an embedding. -/
def labEmb (n M : ℕ) : Rep n M ↪ ℕ := ⟨lab, by
  rintro (a | j) (b | l) h
  · exact congrArg _ (Fin.ext h)
  · have h1 : (a : ℕ) = n + l := h; omega
  · have h1 : n + (j : ℕ) = b := h; omega
  · have h1 : n + (j : ℕ) = n + l := h
    exact congrArg _ (Fin.ext (by omega))⟩

theorem continuous_entry (i j : ℕ) : Continuous fun r : Arr => entry r i j := by
  unfold entry
  split_ifs
  · exact continuous_subtype_val.comp (continuous_apply _)
  · exact continuous_subtype_val.comp (continuous_apply _)
  · exact continuous_const

theorem abs_entry_le (r : Arr) (i j : ℕ) : |entry r i j| ≤ 1 := by
  unfold entry
  split_ifs
  · exact abs_le.mpr (r _).2
  · exact abs_le.mpr (r _).2
  · simp

section test
variable (β) {n M : ℕ} (φ : Fin n → ℝ → ℝ) (T : (Fin n → Fin n → ℝ) → ℝ)

/-- The covariance read off from an array. -/
private def cv (n M : ℕ) (r : Arr) : Matrix (Rep n M) (Rep n M) ℝ :=
  fun i j => β ^ 2 * entry r (lab i) (lab j)

/-- The test function with `M` replicas in the normalizer. -/
private def W (M : ℕ) (r : Arr) : ℝ :=
  T (fun a b : Fin n => entry r a b) * gaussMean (cv β n M r) (quot (M := M) φ)

private theorem continuous_cv : Continuous (cv β n M) :=
  continuous_matrix fun i j => continuous_const.mul (continuous_entry _ _)

private theorem cv_posSemidef {r : Arr} (hr : Psd r) : (cv β n M r).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, cv]
    congr 1
    unfold entry
    rcases lt_trichotomy (lab i : ℕ) (lab j) with h | h | h
    · simp [h, h.not_gt]
    · rw [h]
    · simp [h, h.not_gt]
  · have h1 := hr (n + M) fun i => c (finSumFinEquiv.symm i)
    have hl : ∀ i : Rep n M, ((finSumFinEquiv i : Fin (n + M)) : ℕ) = lab i := by
      rintro (a | j) <;> rfl
    rw [← finSumFinEquiv.sum_comp] at h1
    simp only [← finSumFinEquiv.sum_comp (fun j : Fin (n + M) => _ * _ * entry r _ j),
      Equiv.symm_apply_apply, hl] at h1
    have h2 : star c ⬝ᵥ (cv β n M r).mulVec c =
        β ^ 2 * ∑ i, ∑ j, c i * c j * entry r (lab i) (lab j) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, cv, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    exact mul_nonneg (sq_nonneg β) h1

variable {φ T}

private theorem W_continuousOn (hM : 0 < M) {D : ℝ} (hφ : ∀ a, Growth D (φ a))
    (hT : Continuous T) : ContinuousOn (W β φ T M) {r | Psd r} := by
  have hq := quot_continuous hM hφ
  refine ContinuousOn.mul (hT.comp (continuous_pi fun a => continuous_pi fun b =>
    continuous_entry _ _)).continuousOn ?_
  exact (gaussMean_continuousOn hq.1 hq.2).comp (continuous_cv β).continuousOn
    fun r hr => cv_posSemidef β hr

private theorem W_borel (hM : 0 < M) {D B : ℝ} (hφ : ∀ a, Growth D (φ a)) (hT : Continuous T)
    (hB : ∀ m, |T m| ≤ B) : boundedBorel (W β φ T M) := by
  have hq := quot_continuous hM hφ
  constructor
  · refine Measurable.mul (hT.comp (continuous_pi fun a => continuous_pi fun b =>
      continuous_entry _ _)).measurable ?_
    let κ : Kernel (Matrix (Rep n M) (Rep n M) ℝ) (EuclideanSpace ℝ (Rep n M)) :=
      ⟨fun Q => multivariateGaussian 0 Q,
        measurable_multivariateGaussian.comp (measurable_const.prodMk measurable_id)⟩
    haveI : IsMarkovKernel κ := ⟨fun Q => by
      change IsProbabilityMeasure (multivariateGaussian 0 Q); infer_instance⟩
    have hc : Continuous fun z : EuclideanSpace ℝ (Rep n M) => quot (M := M) φ fun i => z i :=
      hq.1.comp (by fun_prop)
    have h1 : Measurable fun Q => ∫ z, quot (M := M) φ (fun i => z i) ∂κ Q :=
      (hc.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    exact h1.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_const.mul (continuous_entry _ _).measurable)
  · obtain ⟨K, hK⟩ := gaussMean_bound hq.1 hq.2 (β ^ 2)
    refine ⟨B * K, fun r => ?_⟩
    rw [W, abs_mul]
    refine mul_le_mul (hB _) (hK _ fun i j => ?_) (abs_nonneg _) ((abs_nonneg _).trans (hB 0))
    rw [cv, abs_mul, abs_of_nonneg (sq_nonneg β)]
    exact mul_le_of_le_one_right (sq_nonneg β) (abs_entry_le r _ _)

end test

private theorem integrable_loose {ι : Type} [Fintype ι] [DecidableEq ι] (β : ℝ) (N : Network)
    (u : Site N) (w : (ι → Spin N) → ℝ) :
    Integrable (fun g => ∑ σ, gibbsN β N (mask N u g) σ * w σ) (noiseLaw N) := by
  refine integrable_finsetSum _ fun σ _ => Integrable.mul_const ?_ _
  refine (integrable_const (1 : ℝ)).mono' ((continuous_gibbsN β N σ).comp
    (continuous_mask N u)).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gibbsN_nonneg β N _ σ), ← gibbsN_sum β N (mask N u g) (I := ι)]
  exact Finset.single_le_sum (fun τ _ => gibbsN_nonneg β N _ τ) (Finset.mem_univ σ)

private theorem rootMean_sub (N : Network) {f f' : Site N → Site N → Noise N → ℝ}
    (hf : ∀ o u, Integrable (f o u) (noiseLaw N)) (hf' : ∀ o u, Integrable (f' o u) (noiseLaw N)) :
    rootMean N (fun o u g => f o u g - f' o u g) = rootMean N f - rootMean N f' := by
  unfold rootMean
  rw [← avg_sub]
  refine congrArg (avg N) (funext fun o => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_sub (hf o u) (hf' o u), mul_sub]

/-- The finite sums with the overlaps at the root are integrals over the free law. -/
private theorem free_integral {N : Network} {K : ProbabilityMeasure Arr} (hK : IsFreeLaw β N K)
    {n M : ℕ} (hM : 0 < M) {D B : ℝ} {φ : Fin n → ℝ → ℝ} (hφ : ∀ a, Growth D (φ a))
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) (hB : ∀ m, |T m| ≤ B) :
    rootMean N (fun o u g => ∑ ρ : Rep n M → Spin N, gibbsN β N (mask N u g) ρ *
      (T (ov N o fun a => ρ (.inl a)) *
        gaussMean (fun i j => β ^ 2 * ov N o ρ i j) (quot φ))) =
      ∫ r, W β φ T M r ∂(K : Measure Arr) := by
  rw [hK _ (W_borel β hM hφ hT hB)]
  unfold rootMean
  refine congrArg (avg N) (funext fun o => Finset.sum_congr rfl fun u _ => ?_)
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun g => ?_))
  refine (replicas_mean β N (mask N u g) (labEmb n M) fun ρ : Rep n M → Spin N =>
    T (ov N o fun a => ρ (.inl a)) * gaussMean (fun i j => β ^ 2 * ov N o ρ i j)
      (quot φ)).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have h1 : (fun a b : Fin n => entry (localArray N o σ) a b) =
      ov N o fun a : Fin n => σ (labEmb n M (.inl a)) := by
    funext a b; exact entry_local N o σ a b
  have h2 : cv β n M (localArray N o σ) =
      fun i j => β ^ 2 * ov N o (fun i => σ (labEmb n M i)) i j := by
    funext i j; exact congrArg _ (entry_local N o σ _ _)
  simp only [W, h1, h2]

theorem cavity_limit (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) (hN : diffuse N)
    (hK : ∀ m, IsFreeLaw β (N m) (K m)) (hL : Tendsto K atTop (𝓝 L)) (hG : Measurable G)
    (hb : ∀ᵐ ω ∂P₁, ∀ᵐ v ∂(G ω : Measure Hil), ‖v‖ ≤ 1) (hY : Sph.IsField β P₂ Y)
    (hF : ∀ F : Arr → ℝ, boundedBorel F →
      ∫ r, F r ∂(L : Measure Arr) = ∫ z, F (arrOf z.2) ∂sampled P₁ G) :
    CavityLimit β N P₁ P₂ G Y := by
  intro n D B hD φ hφ T hT hB
  set c₀ : ℝ := B * D ^ n * n * (2 * Real.exp ((2 * n * D + 4) ^ 2 * β ^ 2 / 2)) with hc₀
  have hlim : Tendsto (fun M : ℕ => c₀ / Real.sqrt M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
  obtain ⟨M, hM, hsmall⟩ : ∃ M : ℕ, 0 < M ∧ c₀ / Real.sqrt M < ε / 4 :=
    ((eventually_gt_atTop 0).and (hlim.eventually (gt_mem_nhds (by positivity)))).exists
  have hq := quot_continuous hM hφ
  -- the covariance at the neighbor is replaced by the overlaps at the root
  have h1 := swap_cov C hβ hμ N hN (T := fun m : Rep n M → Rep n M → ℝ =>
    T fun a b => m (.inl a) (.inl b)) (fun m => hB _) hq.1 hq.2
  have h2 : Tendsto (fun m => ∫ r, W β φ T M r ∂(K m : Measure Arr)) atTop
      (𝓝 (∫ r, W β φ T M r ∂(L : Measure Arr))) :=
    (tendsto_on_closed hL isClosed_psd (fun m => freeLaw_psd (hK m))
      (W_continuousOn β hM hφ hT)).2
  have h3 := limit_replica (P₂ := P₂) hG hb hY hM hD hφ hT hB
  have h4 : ∫ r, W β φ T M r ∂(L : Measure Arr) =
      ∫ z, W β φ T M (arrOf z.2) ∂sampled P₁ G := hF _ (W_borel β hM hφ hT hB)
  obtain ⟨m₁, hm₁⟩ := Metric.tendsto_atTop'.mp h1 (ε / 4) (by positivity)
  obtain ⟨m₂, hm₂⟩ := Metric.tendsto_atTop'.mp h2 (ε / 4) (by positivity)
  refine ⟨max m₁ m₂, fun m hm => ?_⟩
  have h5 := hm₁ m (lt_of_le_of_lt (le_max_left _ _) hm)
  have h6 := hm₂ m (lt_of_le_of_lt (le_max_right _ _) hm)
  have h7 := finite_replica β (N m) hM hD hφ hB (T := T)
  have h8 : rootMean (N m) (fun o u g => ∑ ρ : Rep n M → Spin (N m),
      gibbsN β (N m) (mask (N m) u g) ρ * (T (fun a b => ov (N m) o ρ (.inl a) (.inl b)) *
        (gaussMean (covAt β (N m) u ρ) (quot φ) -
          gaussMean (fun i j => β ^ 2 * ov (N m) o ρ i j) (quot φ)))) =
      rootMean (N m) (fun o u g => ∑ ρ : Rep n M → Spin (N m),
        gibbsN β (N m) (mask (N m) u g) ρ * (T (ov (N m) o fun a => ρ (.inl a)) *
          gaussMean (covAt β (N m) u ρ) (quot φ))) - ∫ r, W β φ T M r ∂(K m : Measure Arr) := by
    rw [← free_integral (hK m) hM hφ hT hB, ← rootMean_sub (N m)
      (fun o u => integrable_loose β (N m) u _) (fun o u => integrable_loose β (N m) u _)]
    unfold rootMean
    refine congrArg (avg (N m)) (funext fun o => Finset.sum_congr rfl fun u _ => ?_)
    refine congrArg _ (integral_congr_ae (Eventually.of_forall fun g => ?_))
    simp only
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by
      change _ * (T (ov (N m) o fun a => ρ (.inl a)) * _) = _
      ring
  rw [h8, dist_zero_right, Real.norm_eq_abs] at h5
  rw [Real.dist_eq, h4] at h6
  rw [Real.dist_eq]
  have h9 : |∫ z, W β φ T M (arrOf z.2) ∂sampled P₁ G - _| ≤ c₀ / Real.sqrt M := h3
  have h10 := abs_le.mp (h7.trans hsmall.le)
  have h11 := abs_lt.mp h5
  have h12 := abs_lt.mp h6
  have h13 := abs_le.mp (h9.trans hsmall.le)
  have h14 := abs_le.mp h7
  have h15 := abs_le.mp h9
  rw [abs_lt]
  constructor <;> linarith [h14.1, h14.2, h15.1, h15.2]

end SpinGlass.Cav
