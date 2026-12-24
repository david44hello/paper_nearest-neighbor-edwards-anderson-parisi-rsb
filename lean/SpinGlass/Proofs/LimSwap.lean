-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimLoose
public import SpinGlass.Proofs.LimPsi
public import SpinGlass.Proofs.MomNorm
public import SpinGlass.Proofs.NetSync

/-! Synchronization without the couplings at one site. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level}

/-! ### Means over the root and the neighbor -/

/-- The weights `S_ou / n`. -/
def pw (N : Network) (x : Site N × Site N) : ℝ := N.S x.1 x.2 / N.n

theorem pw_nonneg (N : Network) (x : Site N × Site N) : 0 ≤ pw N x :=
  div_nonneg (N.nonneg _ _) (Nat.cast_nonneg _)

theorem avg_pairs (N : Network) (h : Site N → Site N → ℝ) :
    avg N (fun o => ∑ u, N.S o u * h o u) = ∑ x, pw N x * h x.1 x.2 := by
  unfold avg pw
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun u _ => by ring

theorem pw_sum (N : Network) : ∑ x, pw N x = 1 := by
  have h := avg_pairs N fun _ _ => 1
  simp only [mul_one, N.row] at h
  rw [← h, avg_const]

theorem rootMean_pairs (N : Network) (f : Site N → Site N → Noise N → ℝ) :
    rootMean N f = ∑ x : Site N × Site N, pw N x * ∫ g, f x.1 x.2 g ∂noiseLaw N :=
  avg_pairs N fun o u => ∫ g, f o u g ∂noiseLaw N

/-! ### Synchronization -/

/-- Two replicas among the replicas of an array. -/
theorem two_replicas (β : ℝ) (N : Network) (o u : Site N) :
    arrayMean β N ![o, u] (fun R => ((R 0 (rowPair 0) : ℝ) - R 1 (rowPair 0)) ^ 2) =
      ∫ g, ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ *
        (siteOverlap N o (ρ 0) (ρ 1) - siteOverlap N u (ρ 0) (ρ 1)) ^ 2 ∂noiseLaw N := by
  unfold arrayMean
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  exact replicas_mean β N g Fin.valEmbedding fun ρ : Fin 2 → Spin N =>
    (siteOverlap N o (ρ 0) (ρ 1) - siteOverlap N u (ρ 0) (ρ 1)) ^ 2

private theorem sync_bound (β : ℝ) (N : Network) :
    rootMean N (fun o u g => ∑ ρ : Fin 2 → Spin N, gibbsN β N (mask N u g) ρ *
      (siteOverlap N o (ρ 0) (ρ 1) - siteOverlap N u (ρ 0) (ρ 1)) ^ 2) ≤
    2 * Real.sqrt (2 * Real.exp (8 * β ^ 2)) * Real.sqrt (avg N fun o => ∑ u, N.S o u *
      arrayMean β N ![o, u] fun R => ((R 0 (rowPair 0) : ℝ) - R 1 (rowPair 0)) ^ 2) := by
  set K := Real.sqrt (2 * Real.exp (8 * β ^ 2))
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  let x : Site N → Site N → ℝ := fun o u => arrayMean β N ![o, u] fun R =>
    ((R 0 (rowPair 0) : ℝ) - R 1 (rowPair 0)) ^ 2
  have hx0 : ∀ o u, 0 ≤ x o u := fun o u =>
    integral_nonneg fun g => integral_nonneg fun σ => sq_nonneg _
  have h1 : ∀ o u, ∫ g, ∑ ρ : Fin 2 → Spin N, gibbsN β N (mask N u g) ρ *
      (siteOverlap N o (ρ 0) (ρ 1) - siteOverlap N u (ρ 0) (ρ 1)) ^ 2 ∂noiseLaw N ≤
        2 * K * Real.sqrt (x o u) := fun o u => by
    refine (loose_le β N u _).trans ?_
    have h2 : ∫ g, ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ *
        ((siteOverlap N o (ρ 0) (ρ 1) - siteOverlap N u (ρ 0) (ρ 1)) ^ 2) ^ 2 ∂noiseLaw N ≤
          2 ^ 2 * x o u := by
      simp only [x]
      rw [two_replicas, ← integral_const_mul]
      refine integral_mono (integrable_gibbsN β N _) ((integrable_gibbsN β N _).const_mul _)
        fun g => ?_
      beta_reduce
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ _ => ?_
      obtain ⟨h3, h4⟩ := siteOverlap_mem N o (ρ 0) (ρ 1)
      obtain ⟨h5, h6⟩ := siteOverlap_mem N u (ρ 0) (ρ 1)
      set d := siteOverlap N o (ρ 0) (ρ 1) - siteOverlap N u (ρ 0) (ρ 1)
      have h7 : d ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have h8 := gibbsN_nonneg β N g ρ
      have h9 : gibbsN β N g ρ * (d ^ 2) ^ 2 = (gibbsN β N g ρ * d ^ 2) * d ^ 2 := by ring
      rw [h9, mul_comm (2 ^ 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left h7 (mul_nonneg h8 (sq_nonneg _))
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) hK).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
    ring
  rw [rootMean_pairs]
  calc _ ≤ ∑ y : Site N × Site N, pw N y * (2 * K * Real.sqrt (x y.1 y.2)) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y.1 y.2) (pw_nonneg N y)
    _ = 2 * K * ∑ y, pw N y * Real.sqrt (x y.1 y.2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ 2 * K * Real.sqrt (∑ y, pw N y * x y.1 y.2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h := Real.strictConcaveOn_sqrt.concaveOn.le_map_sum (t := Finset.univ) (w := pw N)
          (p := fun y => x y.1 y.2) (fun y _ => pw_nonneg N y) (pw_sum N) fun y _ => hx0 y.1 y.2
        simpa only [smul_eq_mul] using h
    _ = _ := by rw [avg_pairs]

theorem loose_sync (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) (N : ℕ → Network)
    (hN : diffuse N) :
    Tendsto (fun m => rootMean (N m) fun o u g => ∑ ρ : Fin 2 → Spin (N m),
      gibbsN β (N m) (mask (N m) u g) ρ *
        (siteOverlap (N m) o (ρ 0) (ρ 1) - siteOverlap (N m) u (ρ 0) (ρ 1)) ^ 2) atTop (𝓝 0) := by
  have h1 := (overlap_sync C hβ hμ N hN).2
  have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul
    (2 * Real.sqrt (2 * Real.exp (8 * β ^ 2)))
  rw [Real.sqrt_zero, mul_zero] at h2
  refine squeeze_zero (fun m => ?_) (fun m => sync_bound β (N m)) h2
  rw [rootMean_pairs]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (pw_nonneg _ x) (integral_nonneg fun g =>
    Finset.sum_nonneg fun ρ _ => mul_nonneg (gibbsN_nonneg β (N m) _ ρ) (sq_nonneg _))

/-! ### Uniform continuity of the Gaussian mean -/

section unif
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The covariances which occur. -/
private def box (ι : Type) [Fintype ι] (b : ℝ) : Set (ι → ι → ℝ) :=
  {Q | (Matrix.of Q).PosSemidef ∧ ∀ i j, |Q i j| ≤ b}

private theorem isCompact_box (b : ℝ) : IsCompact (box ι b) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hc : ∀ i j, Continuous fun Q : ι → ι → ℝ => Q i j := fun i j =>
      (continuous_apply j).comp (continuous_apply i)
    have h : box ι b = ((⋂ i : ι, ⋂ j : ι, {Q : ι → ι → ℝ | Q j i = Q i j}) ∩
        ⋂ x : ι → ℝ, {Q : ι → ι → ℝ | 0 ≤ ∑ i, x i * ∑ j, Q i j * x j}) ∩
        ⋂ i : ι, ⋂ j : ι, {Q : ι → ι → ℝ | |Q i j| ≤ b} := by
      ext Q
      simp only [box, Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec,
        Matrix.IsHermitian, Set.mem_inter_iff, Set.mem_iInter, ← Matrix.ext_iff,
        Matrix.conjTranspose_apply, star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply]
    rw [h]
    refine ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hc j i) (hc i j)).inter
      (isClosed_iInter fun x => isClosed_le continuous_const ?_)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (continuous_abs.comp (hc i j)) continuous_const)
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_finsetSum _ fun j _ => (hc i j).mul continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : ι → ι → ℝ)) (r := max b 0)).subset fun Q hQ => ?_
    rw [Metric.mem_closedBall, dist_pi_le_iff (le_max_right _ _)]
    refine fun i => (dist_pi_le_iff (le_max_right _ _)).mpr fun j => ?_
    rw [Pi.zero_apply, Pi.zero_apply, Real.dist_eq, sub_zero]
    exact (hQ.2 i j).trans (le_max_left _ _)

private theorem modulus {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ) (hb : Tail Φ) (b : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Q ∈ box ι b, ∀ Q' ∈ box ι b,
      |gaussMean Q Φ - gaussMean Q' Φ| ≤ ε + C * ∑ i, ∑ j, (Q i j - Q' i j) ^ 2 := by
  have hψ : ContinuousOn (fun Q : ι → ι → ℝ => gaussMean (Matrix.of Q) Φ) (box ι b) :=
    (gaussMean_continuousOn hΦ hb).comp (continuous_id (X := ι → ι → ℝ)).continuousOn
      fun Q hQ => hQ.1
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_box b).uniformContinuousOn_of_continuous hψ) ε hε
  obtain ⟨K, hK⟩ := gaussMean_bound hΦ hb b
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  refine ⟨2 * max K 0 / δ ^ 2, by positivity, fun Q hQ Q' hQ' => ?_⟩
  have hsum : 0 ≤ ∑ i, ∑ j, (Q i j - Q' i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  by_cases hd : dist Q Q' < δ
  · have h2 := (h1 Q hQ Q' hQ' hd).le
    rw [Real.dist_eq] at h2
    have h3 : 0 ≤ 2 * max K 0 / δ ^ 2 * ∑ i, ∑ j, (Q i j - Q' i j) ^ 2 := by positivity
    exact h2.trans (by linarith)
  · -- one entry differs by at least `δ`
    obtain ⟨i, j, hij⟩ : ∃ i j, δ ≤ |Q i j - Q' i j| := by
      by_contra hcon
      push Not at hcon
      refine hd ((dist_pi_lt_iff hδ).mpr fun i => (dist_pi_lt_iff hδ).mpr fun j => ?_)
      rw [Real.dist_eq]; exact hcon i j
    have h2 : δ ^ 2 ≤ ∑ i, ∑ j, (Q i j - Q' i j) ^ 2 := by
      calc δ ^ 2 ≤ |Q i j - Q' i j| ^ 2 := pow_le_pow_left₀ hδ.le hij 2
        _ = (Q i j - Q' i j) ^ 2 := sq_abs _
        _ ≤ ∑ j, (Q i j - Q' i j) ^ 2 :=
          Finset.single_le_sum (f := fun j => (Q i j - Q' i j) ^ 2) (fun j _ => sq_nonneg _)
            (Finset.mem_univ j)
        _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, (Q i j - Q' i j) ^ 2)
            (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h3 := (hK Q hQ.2).trans (le_max_left K 0)
    have h4 := (hK Q' hQ'.2).trans (le_max_left K 0)
    have h5 : 2 * max K 0 ≤ 2 * max K 0 / δ ^ 2 * ∑ i, ∑ j, (Q i j - Q' i j) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h6 := abs_sub (gaussMean Q Φ) (gaussMean Q' Φ)
    linarith

end unif

/-! ### The exchange of the covariances -/

section swap
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem ov_box (β : ℝ) (N : Network) (o : Site N) (ρ : ι → Spin N) :
    (fun i j => β ^ 2 * ov N o ρ i j) ∈ box ι (β ^ 2) := by
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, ov, siteOverlap]
      exact congrArg _ (Finset.sum_congr rfl fun y _ => by ring)
    · have h : star c ⬝ᵥ (Matrix.of fun i j => β ^ 2 * ov N o ρ i j).mulVec c =
          β ^ 2 * ∑ y, N.S o y * (∑ i, c i * signVal (ρ i y)) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply, ov,
          siteOverlap, sq (∑ i, c i * signVal (ρ i _)), Finset.sum_mul_sum, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      rw [h]
      exact mul_nonneg (sq_nonneg β) (Finset.sum_nonneg fun y _ =>
        mul_nonneg (N.nonneg o y) (sq_nonneg _))
  · intro i j
    rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
    exact mul_le_of_le_one_right (sq_nonneg β) (abs_le.mpr (siteOverlap_mem N o _ _))

theorem self_overlap (N : Network) (o : Site N) (τ : Spin N) : siteOverlap N o τ τ = 1 := by
  rw [← N.row o]
  exact Finset.sum_congr rfl fun y _ => by rw [signVal_sq, mul_one]

/-- The marginal law of two different replicas. -/
theorem pair_marginal (β : ℝ) (N : Network) (g : Noise N) {i j : ι} (h : i ≠ j)
    (F : Spin N → Spin N → ℝ) : ∑ σ : ι → Spin N, gibbsN β N g σ * F (σ i) (σ j) =
      ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ * F (ρ 0) (ρ 1) := by
  let φ : ι ↪ ℕ := (Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding
  let ψ : Fin 2 ↪ ℕ := ⟨![φ i, φ j], by
    have h' : φ i ≠ φ j := fun h' => h (φ.injective h')
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  rw [← replicas_mean β N g φ fun σ => F (σ i) (σ j), ← replicas_mean β N g ψ fun ρ => F (ρ 0) (ρ 1)]
  rfl

/-- The error of the exchange, for one network and one noise. -/
private theorem swap_point (N : Network) {b : ℝ} (hb : ∀ x y, N.S x y ≤ b) {Φ : (ι → ℝ) → ℝ}
    {ε C : ℝ} (hC : 0 ≤ C) (h : ∀ Q ∈ box ι (β ^ 2), ∀ Q' ∈ box ι (β ^ 2),
      |gaussMean Q Φ - gaussMean Q' Φ| ≤ ε + C * ∑ i, ∑ j, (Q i j - Q' i j) ^ 2)
    {T : (ι → ι → ℝ) → ℝ} {B : ℝ} (hB : ∀ m, |T m| ≤ B) (o u : Site N) (g : Noise N) :
    |∑ ρ : ι → Spin N, gibbsN β N (mask N u g) ρ * (T (ov N o ρ) *
      (gaussMean (covAt β N u ρ) Φ - gaussMean (fun i j => β ^ 2 * ov N o ρ i j) Φ))| ≤
    B * ε + B * C * (Fintype.card ι : ℝ) ^ 2 * (2 * β ^ 4) * (b ^ 2 +
      ∑ ρ : Fin 2 → Spin N, gibbsN β N (mask N u g) ρ *
        (siteOverlap N o (ρ 0) (ρ 1) - siteOverlap N u (ρ 0) (ρ 1)) ^ 2) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hw := gibbsN_nonneg (I := ι) β N (mask N u g)
  set s := ∑ ρ : Fin 2 → Spin N, gibbsN β N (mask N u g) ρ *
    (siteOverlap N o (ρ 0) (ρ 1) - siteOverlap N u (ρ 0) (ρ 1)) ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun ρ _ =>
    mul_nonneg (gibbsN_nonneg β N _ ρ) (sq_nonneg _)
  have hbb : N.S u u ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (N.nonneg u u) (hb u u) 2
  -- one entry of the two covariances
  have h1 : ∀ (ρ : ι → Spin N) i j, (covAt β N u ρ i j - β ^ 2 * ov N o ρ i j) ^ 2 ≤
      2 * β ^ 4 * (b ^ 2 + (siteOverlap N o (ρ i) (ρ j) - siteOverlap N u (ρ i) (ρ j)) ^ 2) :=
    fun ρ i j => by
      have h2 : (signVal (ρ i u) * signVal (ρ j u)) ^ 2 = 1 := by
        rw [mul_pow, sq, sq, signVal_sq, signVal_sq, one_mul]
      set x := siteOverlap N o (ρ i) (ρ j) - siteOverlap N u (ρ i) (ρ j) with hx
      set e := signVal (ρ i u) * signVal (ρ j u)
      have h3 : covAt β N u ρ i j - β ^ 2 * ov N o ρ i j = -(β ^ 2 * (x + N.S u u * e)) := by
        rw [covAt, ov, hx]; ring
      have h4 : (N.S u u * e) ^ 2 = N.S u u ^ 2 := by rw [mul_pow, h2, mul_one]
      rw [h3, neg_sq, mul_pow, show (β ^ 2) ^ 2 = β ^ 4 by ring]
      have h5 : (x + N.S u u * e) ^ 2 ≤ 2 * (b ^ 2 + x ^ 2) := by
        nlinarith [sq_nonneg (x - N.S u u * e)]
      calc _ ≤ β ^ 4 * (2 * (b ^ 2 + x ^ 2)) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring
  have h6 : ∀ i j : ι, ∑ ρ : ι → Spin N, gibbsN β N (mask N u g) ρ *
      (siteOverlap N o (ρ i) (ρ j) - siteOverlap N u (ρ i) (ρ j)) ^ 2 ≤ s := fun i j => by
    by_cases hij : i = j
    · subst hij
      simpa [self_overlap] using hs0
    · exact (pair_marginal β N (mask N u g) hij fun τ τ' =>
        (siteOverlap N o τ τ' - siteOverlap N u τ τ') ^ 2).le
  calc _ ≤ ∑ ρ : ι → Spin N, gibbsN β N (mask N u g) ρ * (B * (ε + C * ∑ i, ∑ j,
        2 * β ^ 4 * (b ^ 2 + (siteOverlap N o (ρ i) (ρ j) - siteOverlap N u (ρ i) (ρ j)) ^ 2))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
        rw [abs_mul, abs_of_nonneg (hw ρ), abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (hw ρ)
        have h7 := h (covAt β N u ρ) ⟨covAt_posSemidef β N u ρ, abs_covAt_le β N u ρ⟩ _
          (ov_box β N o ρ)
        refine mul_le_mul (hB _) (h7.trans ?_) (abs_nonneg _) hB0
        exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => h1 ρ i j) hC) _
    _ = B * ε + B * C * (2 * β ^ 4) * ∑ i : ι, ∑ j : ι, (b ^ 2 + ∑ ρ : ι → Spin N,
        gibbsN β N (mask N u g) ρ *
          (siteOverlap N o (ρ i) (ρ j) - siteOverlap N u (ρ i) (ρ j)) ^ 2) := by
        have h8 : ∀ ρ : ι → Spin N, gibbsN β N (mask N u g) ρ * (B * (ε + C * ∑ i, ∑ j,
            2 * β ^ 4 * (b ^ 2 + (siteOverlap N o (ρ i) (ρ j) -
              siteOverlap N u (ρ i) (ρ j)) ^ 2))) =
            gibbsN β N (mask N u g) ρ * (B * ε) + B * C * (2 * β ^ 4) * ∑ i, ∑ j,
              (gibbsN β N (mask N u g) ρ * b ^ 2 + gibbsN β N (mask N u g) ρ *
                (siteOverlap N o (ρ i) (ρ j) - siteOverlap N u (ρ i) (ρ j)) ^ 2) := fun ρ => by
          simp only [Finset.mul_sum, mul_add]
          congr 1
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        simp only [h8]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, gibbsN_sum, one_mul, ← Finset.mul_sum]
        congr 2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, gibbsN_sum, one_mul]
    _ ≤ B * ε + B * C * (2 * β ^ 4) * ∑ _i : ι, ∑ _j : ι, (b ^ 2 + s) := by
        refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          add_le_add_right (h6 i j) _
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- The covariance of the fields at the neighbor is replaced by the overlaps at the root. -/
theorem swap_cov (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) (N : ℕ → Network)
    (hN : diffuse N) {ι : Type} [Fintype ι] [DecidableEq ι] {T : (ι → ι → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ m, |T m| ≤ B) {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ) (hb : Tail Φ) :
    Tendsto (fun m => rootMean (N m) fun o u g => ∑ ρ : ι → Spin (N m),
      gibbsN β (N m) (mask (N m) u g) ρ * (T (ov (N m) o ρ) *
        (gaussMean (covAt β (N m) u ρ) Φ - gaussMean (fun i j => β ^ 2 * ov (N m) o ρ i j) Φ)))
      atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
  obtain ⟨K, hK, hmod⟩ := modulus hΦ hb (β ^ 2) (ε := ε / (2 * (B + 1))) (by positivity)
  set c := B * K * (Fintype.card ι : ℝ) ^ 2 * (2 * β ^ 4) with hc
  have hc0 : 0 ≤ c := by positivity
  set θ := min 1 (ε / (8 * (c + 1))) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hsync := loose_sync C hβ hμ N hN
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp ((hN θ hθ0).and (hsync.eventually (gt_mem_nhds hθ0)))
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨h1, h2⟩ := hm₀ m hm.le
  rw [dist_zero_right, Real.norm_eq_abs, rootMean_pairs]
  set s : Site (N m) → Site (N m) → Noise (N m) → ℝ := fun o u g => ∑ ρ : Fin 2 → Spin (N m),
    gibbsN β (N m) (mask (N m) u g) ρ *
      (siteOverlap (N m) o (ρ 0) (ρ 1) - siteOverlap (N m) u (ρ 0) (ρ 1)) ^ 2 with hsdef
  have hsi : ∀ o u, Integrable (s o u) (noiseLaw (N m)) := fun o u =>
    loose_sum_integrable β (N m) u _
  have h3 : ∀ o u, |∫ g, ∑ ρ : ι → Spin (N m), gibbsN β (N m) (mask (N m) u g) ρ *
      (T (ov (N m) o ρ) * (gaussMean (covAt β (N m) u ρ) Φ -
        gaussMean (fun i j => β ^ 2 * ov (N m) o ρ i j) Φ)) ∂noiseLaw (N m)| ≤
        B * (ε / (2 * (B + 1))) + c * θ ^ 2 + c * ∫ g, s o u g ∂noiseLaw (N m) := fun o u => by
    refine abs_integral_le_integral_abs.trans ?_
    calc _ ≤ ∫ g, (B * (ε / (2 * (B + 1))) + c * θ ^ 2 + c * s o u g) ∂noiseLaw (N m) := by
          refine integral_mono (loose_sum_integrable β (N m) u _).abs
            ((integrable_const _).add ((hsi o u).const_mul c)) fun g => ?_
          refine (swap_point (N m) h1 hK hmod hB o u g).trans (le_of_eq ?_)
          rw [← hc]
          simp only [s]
          ring
      _ = _ := by
          rw [integral_add (integrable_const _) ((hsi o u).const_mul c), integral_const_mul]
          simp
  have h4 : ∑ x : Site (N m) × Site (N m), pw (N m) x * ∫ g, s x.1 x.2 g ∂noiseLaw (N m) < θ := by
    rw [← rootMean_pairs]; exact h2
  calc _ ≤ ∑ x : Site (N m) × Site (N m), pw (N m) x * (B * (ε / (2 * (B + 1))) + c * θ ^ 2 +
        c * ∫ g, s x.1 x.2 g ∂noiseLaw (N m)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg (pw_nonneg (N m) x)]
        exact mul_le_mul_of_nonneg_left (h3 x.1 x.2) (pw_nonneg (N m) x)
    _ = B * (ε / (2 * (B + 1))) + c * θ ^ 2 +
        c * ∑ x : Site (N m) × Site (N m), pw (N m) x * ∫ g, s x.1 x.2 g ∂noiseLaw (N m) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, pw_sum, one_mul,
          Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ B * (ε / (2 * (B + 1))) + c * θ + c * θ := by
        have h5 : θ ^ 2 ≤ θ := by
          have := min_le_left 1 (ε / (8 * (c + 1)))
          nlinarith [hθ0.le]
        have h6 := mul_le_mul_of_nonneg_left h5 hc0
        have h7 := mul_le_mul_of_nonneg_left h4.le hc0
        linarith
    _ < ε := by
        have h8 : B * (ε / (2 * (B + 1))) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
        have h9 : c * θ ≤ ε / 8 := by
          have h10 := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / (8 * (c + 1)))) hc0
          refine h10.trans ?_
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

end swap

end SpinGlass.Cav
