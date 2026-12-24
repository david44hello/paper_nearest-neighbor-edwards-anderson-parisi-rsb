-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimSwap
public import SpinGlass.Proofs.MomIbp
public import SpinGlass.Proofs.LimStar

/-! The mean of the field at one site times the spin, by integration by parts. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

section one
variable (β : ℝ) (N : Network) (u : Site N)

private theorem gibbs_wt (g : Noise N) (σ : Spin N) :
    gibbs β N g σ = wt (cf β N) 0 g σ / ∑ τ, wt (cf β N) 0 g τ := by
  simp only [gibbs, wt, energy_eq_coef, Pi.zero_apply, zero_add, cf]

private theorem sum_two (F : Spin N → Spin N → ℝ) (g : Noise N) :
    ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ * F (ρ 0) (ρ 1) =
      ∑ σ, ∑ τ, gibbs β N g σ * gibbs β N g τ * F σ τ := by
  rw [← (finTwoArrowEquiv (Spin N)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  simp [gibbsN, Fin.prod_univ_two, finTwoArrowEquiv]

private theorem tilt2_eq (F : Spin N → Spin N → ℝ) (g : Noise N) :
    tilt2 Finset.univ (cf β N) 0 F g = ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ * F (ρ 0) (ρ 1) := by
  rw [sum_two, tilt2, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [gibbs_wt, gibbs_wt]
  ring

end one

theorem net_mean (β : ℝ) (N : Network) (u : Site N) :
    ∫ g, ∑ σ, gibbs β N g σ * (signVal (σ u) * fieldAt β N u g σ) ∂noiseLaw N =
      β ^ 2 * (1 - ∫ g, ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ *
        (signVal (ρ 0 u) * signVal (ρ 1 u) * siteOverlap N u (ρ 0) (ρ 1)) ∂noiseLaw N) := by
  have hne : (Finset.univ : Finset (Spin N)).Nonempty := Finset.univ_nonempty
  -- the mean as a sum over the couplings
  have h1 : ∀ g, ∑ σ, gibbs β N g σ * (signVal (σ u) * fieldAt β N u g σ) =
      ∑ e, ind N u e * (g e * tilt Finset.univ (cf β N) 0 (fun σ => cf β N σ e) g) := fun g => by
    simp only [spin_field, tilt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [gibbs_wt]; ring
  have h2 : ∀ e, ∫ g, g e * tilt Finset.univ (cf β N) 0 (fun σ => cf β N σ e) g ∂noiseLaw N =
      ∫ g, tilt2 Finset.univ (cf β N) 0 (fun σ τ => cf β N σ e * (cf β N σ e - cf β N τ e)) g
        ∂noiseLaw N := fun e => by
    have h := logSum_ibp hne (cf β N) (fun _ => 1) 0 e
    simp only [one_mul] at h
    exact h
  have hi : ∀ e, Integrable (fun g : Noise N => ind N u e * (g e * tilt Finset.univ (cf β N) 0
      (fun σ => cf β N σ e) g)) (noiseLaw N) := fun e => by
    refine Integrable.const_mul ?_ _
    refine ((integrable_coord e).mul_const (∑ σ, |cf β N σ e|)).mono'
      ((continuous_apply e).mul (continuous_tilt hne _ _ _)).aestronglyMeasurable
      (Eventually.of_forall fun g => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (abs_tilt_le hne _ _ _ g) (abs_nonneg _)
  simp only [h1]
  rw [integral_finsetSum _ fun e _ => hi e]
  simp only [integral_const_mul, h2]
  -- collect the couplings
  have h3 : ∀ e, ind N u e * ∫ g, tilt2 Finset.univ (cf β N) 0
      (fun σ τ => cf β N σ e * (cf β N σ e - cf β N τ e)) g ∂noiseLaw N =
      ∫ g, ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ *
        (ind N u e * (cf β N (ρ 0) e * (cf β N (ρ 0) e - cf β N (ρ 1) e))) ∂noiseLaw N := fun e => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    beta_reduce
    rw [tilt2_eq β N (fun σ τ => cf β N σ e * (cf β N σ e - cf β N τ e)) g, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  simp only [h3]
  rw [← integral_finsetSum _ fun e _ => integrable_gibbsN β N _]
  have h4 : ∀ g, ∑ e, ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ *
      (ind N u e * (cf β N (ρ 0) e * (cf β N (ρ 0) e - cf β N (ρ 1) e))) =
      β ^ 2 - β ^ 2 * ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ *
        (signVal (ρ 0 u) * signVal (ρ 1 u) * siteOverlap N u (ρ 0) (ρ 1)) := fun g => by
    rw [Finset.sum_comm]
    have h5 : ∀ ρ : Fin 2 → Spin N, ∑ e, gibbsN β N g ρ *
        (ind N u e * (cf β N (ρ 0) e * (cf β N (ρ 0) e - cf β N (ρ 1) e))) =
        gibbsN β N g ρ * β ^ 2 - β ^ 2 * (gibbsN β N g ρ *
          (signVal (ρ 0 u) * signVal (ρ 1 u) * siteOverlap N u (ρ 0) (ρ 1))) := fun ρ => by
      rw [← Finset.mul_sum]
      have h6 : ∀ e, ind N u e * (cf β N (ρ 0) e * (cf β N (ρ 0) e - cf β N (ρ 1) e)) =
          ind N u e * (cf β N (ρ 0) e * cf β N (ρ 0) e) -
            ind N u e * (cf β N (ρ 0) e * cf β N (ρ 1) e) := fun e => by ring
      simp only [h6]
      rw [Finset.sum_sub_distrib, cov_star, cov_star, self_overlap, signVal_sq]
      ring
    simp only [h5]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, gibbsN_sum, one_mul, ← Finset.mul_sum]
  simp only [h4]
  rw [integral_sub (integrable_const _) ((integrable_gibbsN β N _).const_mul _),
    integral_const_mul]
  simp
  ring

theorem field_limit (C : Cited) {β : ℝ} (hβ : 1 < β) {μ : ProbabilityMeasure Level}
    (hμ : IsParisiMeasure β μ) {N : ℕ → Network} (hN : diffuse N) :
    Tendsto (fun m => rootMean (N m) fun _ u g =>
        ∑ σ, gibbs β (N m) g σ * (signVal (σ u) * fieldAt β (N m) u g σ)) atTop
      (𝓝 (β ^ 2 * (1 - ∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level)))) := by
  obtain ⟨hs1, hs2⟩ := overlap_sync C hβ hμ N hN
  -- the overlap at the neighbor, and at the root in its place
  let X : ∀ N : Network, Site N → Site N → ℝ := fun N o u => ∫ g, ∑ ρ : Fin 2 → Spin N,
    gibbsN β N g ρ * (signVal (ρ 0 u) * signVal (ρ 1 u) * siteOverlap N o (ρ 0) (ρ 1)) ∂noiseLaw N
  let x : ∀ N : Network, Site N → Site N → ℝ := fun N o u => arrayMean β N ![o, u] fun R =>
    ((R 0 (rowPair 0) : ℝ) - R 1 (rowPair 0)) ^ 2
  have hx0 : ∀ N o u, 0 ≤ x N o u := fun N o u =>
    integral_nonneg fun g => integral_nonneg fun σ => sq_nonneg _
  have hdiff : ∀ N o u, |X N u u - X N o u| ≤ Real.sqrt (x N o u) := fun N o u => by
    refine Real.abs_le_sqrt ?_
    simp only [X, x]
    rw [two_replicas, ← integral_sub (integrable_gibbsN β N _) (integrable_gibbsN β N _)]
    set F : Noise N → ℝ := fun g => ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ *
        (signVal (ρ 0 u) * signVal (ρ 1 u) * siteOverlap N u (ρ 0) (ρ 1)) -
      ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ *
        (signVal (ρ 0 u) * signVal (ρ 1 u) * siteOverlap N o (ρ 0) (ρ 1)) with hF
    have hFi : Integrable F (noiseLaw N) := (integrable_gibbsN β N _).sub (integrable_gibbsN β N _)
    have hpt : ∀ g, F g ^ 2 ≤ ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ *
        (siteOverlap N o (ρ 0) (ρ 1) - siteOverlap N u (ρ 0) (ρ 1)) ^ 2 := fun g => by
      have h1 : F g = ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ * (signVal (ρ 0 u) * signVal (ρ 1 u) *
          (siteOverlap N u (ρ 0) (ρ 1) - siteOverlap N o (ρ 0) (ρ 1))) := by
        simp only [hF]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ρ _ => by ring
      have h2 := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := Finset.univ) (w := gibbsN (I := Fin 2) β N g)
        (p := fun ρ => signVal (ρ 0 u) * signVal (ρ 1 u) *
          (siteOverlap N u (ρ 0) (ρ 1) - siteOverlap N o (ρ 0) (ρ 1)))
        (fun ρ _ => gibbsN_nonneg β N g ρ) (gibbsN_sum β N g) fun _ _ => Set.mem_univ _
      simp only [smul_eq_mul] at h2
      rw [h1]
      refine h2.trans (le_of_eq (Finset.sum_congr rfl fun ρ _ => ?_))
      rw [mul_pow, mul_pow, sq (signVal _), sq (signVal _), signVal_sq, signVal_sq]
      ring
    have hRi := integrable_gibbsN β N fun ρ : Fin 2 → Spin N =>
      (siteOverlap N o (ρ 0) (ρ 1) - siteOverlap N u (ρ 0) (ρ 1)) ^ 2
    have hF2 : Integrable (fun g => F g ^ 2) (noiseLaw N) := by
      refine hRi.mono' (hFi.aestronglyMeasurable.pow 2) (Eventually.of_forall fun g => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt g
    have h3 := (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (μ := noiseLaw N) (f := F)
      (continuous_pow 2).continuousOn isClosed_univ (Eventually.of_forall fun _ => Set.mem_univ _)
      hFi hF2
    exact h3.trans (integral_mono hF2 hRi hpt)
  -- the mean with the overlap at the root
  have hroot : ∀ N : Network, avg N (fun o => ∑ u, N.S o u * X N o u) =
      avg N fun o => arrayMean β N ![o] fun R => (R 0 (rowPair 0) : ℝ) ^ 2 := fun N => by
    refine congrArg (avg N) (funext fun o => ?_)
    have h1 : arrayMean β N ![o] (fun R => (R 0 (rowPair 0) : ℝ) ^ 2) = ∫ g, ∑ ρ : Fin 2 → Spin N,
        gibbsN β N g ρ * siteOverlap N o (ρ 0) (ρ 1) ^ 2 ∂noiseLaw N := by
      unfold arrayMean
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      exact replicas_mean β N g Fin.valEmbedding fun ρ : Fin 2 → Spin N =>
        siteOverlap N o (ρ 0) (ρ 1) ^ 2
    rw [h1]
    simp only [X, ← integral_const_mul]
    rw [← integral_finsetSum _ fun u _ => (integrable_gibbsN β N _).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    conv_rhs => rw [sq, siteOverlap, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [siteOverlap]; ring
  have hlim : Tendsto (fun m => avg (N m) fun o => ∑ u, (N m).S o u * X (N m) u u) atTop
      (𝓝 (∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level))) := by
    have h1 : Tendsto (fun m => Real.sqrt (avg (N m) fun o => ∑ u, (N m).S o u * x (N m) o u))
        atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hs2
      rwa [Real.sqrt_zero] at this
    have h2 : Tendsto (fun m => (avg (N m) fun o => ∑ u, (N m).S o u * X (N m) u u) -
        avg (N m) fun o => ∑ u, (N m).S o u * X (N m) o u) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m => ?_) h1
      rw [Real.norm_eq_abs, avg_pairs (N m) fun _ u => X (N m) u u, avg_pairs (N m) (X (N m)),
        avg_pairs (N m) (x (N m)), ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ y, pw (N m) y * Real.sqrt (x (N m) y.1 y.2) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
            rw [← mul_sub, abs_mul, abs_of_nonneg (pw_nonneg _ y)]
            exact mul_le_mul_of_nonneg_left (hdiff (N m) y.1 y.2) (pw_nonneg _ y)
        _ ≤ _ := by
            have h := Real.strictConcaveOn_sqrt.concaveOn.le_map_sum (t := Finset.univ)
              (w := pw (N m)) (p := fun y => x (N m) y.1 y.2) (fun y _ => pw_nonneg _ y)
              (pw_sum _) fun y _ => hx0 (N m) y.1 y.2
            simpa only [smul_eq_mul] using h
    have h3 := h2.add (hs1.congr fun m => (hroot (N m)).symm)
    simpa using h3
  refine ((tendsto_const_nhds.sub hlim).const_mul (β ^ 2)).congr fun m => ?_
  unfold rootMean
  simp only [net_mean]
  rw [avg_pairs (N m) fun _ u => X (N m) u u]
  change _ = avg (N m) fun o => ∑ u, (N m).S o u * (β ^ 2 * (1 - X (N m) u u))
  rw [avg_pairs (N m) fun _ u => β ^ 2 * (1 - X (N m) u u)]
  have h4 := pw_sum (N m)
  calc _ = β ^ 2 * (∑ y, pw (N m) y - ∑ y, pw (N m) y * X (N m) y.2 y.2) := by rw [h4]
    _ = _ := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring

end SpinGlass.Cav
