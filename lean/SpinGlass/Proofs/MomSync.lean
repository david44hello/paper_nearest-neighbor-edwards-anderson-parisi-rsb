-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.PairGap
public import SpinGlass.Proofs.MomLimit
public import SpinGlass.Proofs.MomSyncDet
public import SpinGlass.Proofs.MomLink

/-! Section 6.1: synchronization of neighboring local overlaps, uniformly over all networks
with small entries, and its limit along a sequence. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable {β : ℝ} {μ : ProbabilityMeasure Level}

theorem edgeSq_nonneg (N : Network) (v : Site N → ℝ) : 0 ≤ edgeSq N v :=
  avg_nonneg N fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (N.nonneg _ _) (sq_nonneg _)

theorem edgeSq_le_four (N : Network) {v : Site N → ℝ} (hv : ∀ x, |v x| ≤ 1) : edgeSq N v ≤ 4 := by
  refine avg_le N fun x => ?_
  calc ∑ y, N.S x y * (act N.S v x - act N.S v y) ^ 2 ≤ ∑ y, N.S x y * 4 := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (N.nonneg x y)
        have h1 := abs_le.mp (abs_act_le N.isKernel hv x)
        have h2 := abs_le.mp (abs_act_le N.isKernel hv y)
        nlinarith
    _ = 4 := by rw [← Finset.sum_mul, N.row, one_mul]

/-- With probability close to one a pair of replicas is almost synchronized. -/
theorem sync_prob (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ b : ℝ, 0 < b ∧ ∀ N : Network, (∀ x y, N.S x y ≤ b) →
      annProb β N {ρ : Fin 2 → Spin N |
        ¬(|sqNorm N (act N.S (spinProd N (ρ 0) (ρ 1))) - quad N N.S (spinProd N (ρ 0) (ρ 1))| ≤ τ ∧
          edgeSq N (spinProd N (ρ 0) (ρ 1)) ≤ τ)} ≤ τ := by
  obtain ⟨a, ha, hgap⟩ := pair_gap C hβ hμ
  have hβ0 : 0 < β := by linarith
  set w : ℝ := τ / 12 with hw
  have hw0 : 0 < w := by positivity
  set θ : ℝ := a * w ^ 2 / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨c, hc, hsmall⟩ := annealed_small β (Fin 2) hθ0
  set e : ℝ := min (θ / 4) (c / 2) with he
  have he0 : 0 < e := lt_min (by positivity) (by positivity)
  set ε : ℝ := min e ((τ / 8) ^ 2) with hε
  have hε0 : 0 < ε := lt_min he0 (by positivity)
  have hε1 : ε ≤ θ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ c / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : Real.sqrt ε ≤ τ / 8 := by
    rw [← Real.sqrt_sq (show 0 ≤ τ / 8 by positivity)]
    exact Real.sqrt_le_sqrt (min_le_right _ _)
  obtain ⟨b₁, hb₁, h⟩ := hgap 1 ε hε0
  obtain ⟨b₂, hb₂, hP⟩ := pressure_near C hβ0 hμ (ε := θ / 4) (by positivity)
  refine ⟨min (min b₁ b₂) (c / 2 * τ), lt_min (lt_min hb₁ hb₂) (by positivity), fun N hN => ?_⟩
  have hN1 : ∀ x y, N.S x y ≤ b₁ :=
    fun x y => (hN x y).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hN2 : ∀ x y, N.S x y ≤ b₂ :=
    fun x y => (hN x y).trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨ι, _, cls, r, hcard, hcov, hcls⟩ := h N hN1 N.S N.isKernel hN1 fun _ => 0
  classical
  -- the classes whose profile is not almost fixed by the kernel
  let bad : ι → Set (Fin 2 → Spin N) := fun i =>
    if w ^ 2 < sqNorm N (fun x => r i x - act N.S (r i) x) then (cls i : Set _) else ∅
  have hsub : {ρ : Fin 2 → Spin N |
      ¬(|sqNorm N (act N.S (spinProd N (ρ 0) (ρ 1))) - quad N N.S (spinProd N (ρ 0) (ρ 1))| ≤ τ ∧
        edgeSq N (spinProd N (ρ 0) (ρ 1)) ≤ τ)} ⊆ ⋃ i, bad i := by
    intro ρ hρ
    obtain ⟨i, hi⟩ := hcov ρ
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    by_cases hb : w ^ 2 < sqNorm N (fun x => r i x - act N.S (r i) x)
    · simp only [bad, hb, ite_true]; exact hi
    · exfalso
      obtain ⟨hr, hσ, -⟩ := hcls i
      obtain ⟨-, h1, -⟩ := hσ ρ hi
      have h2 := sync_det N (z := spinProd N (ρ 0) (ρ 1)) (fun x => (abs_spinProd N _ _ x).le) hr
        h1 (not_lt.mp hb)
      rw [Real.sqrt_sq hw0.le] at h2
      exact hρ ⟨h2.1.trans (by linarith), h2.2.trans (by linarith)⟩
  have hbad : ∀ i, annProb β N (bad i) ≤ Real.exp (-c * N.n) := by
    intro i
    by_cases hb : w ^ 2 < sqNorm N (fun x => r i x - act N.S (r i) x)
    · simp only [bad, hb, ite_true]
      rcases (cls i).eq_empty_or_nonempty with he' | hne
      · rw [he']
        simp only [Finset.coe_empty, annProb, Set.indicator_empty]
        rw [annMean_const]; exact (Real.exp_pos _).le
      · refine hsmall N (cls i) hne ?_
        have h1 := (hcls i).2.2 (cls i) subset_rfl hne
        rw [pressureOn_eq] at h1
        have h2 := (abs_le.mp (hP N hN2)).1
        have h3 : ((Fintype.card (Fin 2) : ℕ) : ℝ) = 2 := by simp
        rw [h3]
        have h4 : a * w ^ 2 ≤ a * sqNorm N (fun x => r i x - act N.S (r i) x) := by gcongr
        have h5 : a * w ^ 2 = 2 * θ := by rw [hθ]; ring
        linarith
    · simp only [bad, hb, ite_false, annProb, Set.indicator_empty]
      rw [annMean_const]; exact (Real.exp_pos _).le
  calc _ ≤ annProb β N (⋃ i, bad i) := annProb_mono hsub
    _ ≤ Fintype.card ι * Real.exp (-c * N.n) := annProb_iUnion_le _ hbad
    _ ≤ Real.exp (ε * N.n) * Real.exp (-c * N.n) := by gcongr
    _ ≤ Real.exp (-(c / 2) * N.n) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := N_pos N
        nlinarith
    _ ≤ τ := exp_small N hN (by positivity) hτ (min_le_right _ _)

/-- The same in the mean. -/
theorem sync_mean (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ b : ℝ, 0 < b ∧ ∀ N : Network, (∀ x y, N.S x y ≤ b) →
      annMean β N (fun ρ : Fin 2 → Spin N => edgeSq N (spinProd N (ρ 0) (ρ 1))) ≤ τ ∧
      |annMean β N (fun ρ : Fin 2 → Spin N => sqNorm N (act N.S (spinProd N (ρ 0) (ρ 1)))) -
        annMean β N (fun ρ : Fin 2 → Spin N => quad N N.S (spinProd N (ρ 0) (ρ 1)))| ≤ τ := by
  obtain ⟨b, hb, h⟩ := sync_prob C hβ hμ (τ := τ / 8) (by positivity)
  refine ⟨b, hb, fun N hN => ?_⟩
  have hp := h N hN
  have hz : ∀ ρ : Fin 2 → Spin N, ∀ x, |spinProd N (ρ 0) (ρ 1) x| ≤ 1 :=
    fun ρ x => (abs_spinProd N _ _ x).le
  have hR : ∀ ρ : Fin 2 → Spin N, |sqNorm N (act N.S (spinProd N (ρ 0) (ρ 1))) -
      quad N N.S (spinProd N (ρ 0) (ρ 1))| ≤ 2 := by
    intro ρ
    have h1 := sqNorm_nonneg N (act N.S (spinProd N (ρ 0) (ρ 1)))
    have h2 := sqNorm_le_sq N (abs_act_le N.isKernel (hz ρ))
    have h3 := quad_le_one N N.isKernel (hz ρ)
    have h4 : -1 ≤ quad N N.S (spinProd N (ρ 0) (ρ 1)) := by
      have h5 : |quad N N.S (spinProd N (ρ 0) (ρ 1))| ≤ 1 := by
        refine (abs_avg_le N _).trans (avg_le N fun x => ?_)
        rw [abs_mul, abs_spinProd, one_mul]
        exact abs_act_le N.isKernel (hz ρ) x
      exact (abs_le.mp h5).1
    rw [abs_le]; constructor <;> linarith
  have key : ∀ f : (Fin 2 → Spin N) → ℝ, (∀ ρ, f ρ ≤ 4) →
      (∀ ρ, (|sqNorm N (act N.S (spinProd N (ρ 0) (ρ 1))) - quad N N.S (spinProd N (ρ 0) (ρ 1))| ≤ τ / 8 ∧
        edgeSq N (spinProd N (ρ 0) (ρ 1)) ≤ τ / 8) → f ρ ≤ τ / 8) → annMean β N f ≤ τ := by
    intro f hf4 hf
    have h1 := annMean_le_off (β := β) (N := N) (f := fun ρ => 1 / 4 * f ρ) (c := τ / 32)
      (A := {ρ | ¬(|sqNorm N (act N.S (spinProd N (ρ 0) (ρ 1))) -
        quad N N.S (spinProd N (ρ 0) (ρ 1))| ≤ τ / 8 ∧ edgeSq N (spinProd N (ρ 0) (ρ 1)) ≤ τ / 8)})
      (by positivity) (fun ρ => by linarith [hf4 ρ])
      (fun ρ hρ => by linarith [hf ρ (not_not.mp hρ)])
    rw [annMean_mul] at h1
    linarith
  refine ⟨key _ (fun ρ => edgeSq_le_four N (hz ρ)) fun ρ hρ => hρ.2, ?_⟩
  have h1 := key (fun ρ => sqNorm N (act N.S (spinProd N (ρ 0) (ρ 1))) -
    quad N N.S (spinProd N (ρ 0) (ρ 1))) (fun ρ => by linarith [(abs_le.mp (hR ρ)).2])
    fun ρ hρ => (abs_le.mp hρ.1).2
  have h2 := key (fun ρ => quad N N.S (spinProd N (ρ 0) (ρ 1)) -
    sqNorm N (act N.S (spinProd N (ρ 0) (ρ 1)))) (fun ρ => by linarith [(abs_le.mp (hR ρ)).1])
    fun ρ hρ => by linarith [(abs_le.mp hρ.1).1]
  have hs : ∀ f f' : (Fin 2 → Spin N) → ℝ,
      annMean β N (fun ρ => f ρ - f' ρ) = annMean β N f - annMean β N f' := by
    intro f f'
    have h3 : annMean β N (fun ρ => f ρ - f' ρ) = annMean β N (fun ρ => f ρ + -1 * f' ρ) := by
      congr 1; funext ρ; ring
    rw [h3, annMean_add, annMean_mul]; ring
  rw [hs] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- The first two replicas in the array. -/
theorem arrayMean_pair (β : ℝ) (N : Network) {s : ℕ} (x : Fin s → Site N)
    (f : (Fin s → ℝ) → ℝ) :
    arrayMean β N x (fun R => f fun i => (R i (rowPair 0) : ℝ)) =
      annMean β N fun ρ : Fin 2 → Spin N => f fun i => act N.S (spinProd N (ρ 0) (ρ 1)) (x i) := by
  unfold arrayMean annMean
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  exact replicas_mean β N g (Fin.valEmbedding (n := 2))
    fun ρ => f fun i => act N.S (spinProd N (ρ 0) (ρ 1)) (x i)

theorem annMean_avg {I : Type} [Fintype I] [DecidableEq I] (β : ℝ) (N : Network)
    (f : Site N → (I → Spin N) → ℝ) :
    avg N (fun o => annMean β N (f o)) = annMean β N fun σ => avg N fun o => f o σ := by
  unfold avg
  rw [← annMean_sum, div_eq_inv_mul, ← annMean_mul]
  congr 1; funext σ
  rw [div_eq_inv_mul]

theorem sync_limit (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (N : ℕ → Network) (hN : diffuse N) :
    Tendsto (fun m => avg (N m) fun o =>
      arrayMean β (N m) ![o] fun R => (R 0 (rowPair 0) : ℝ) ^ 2) atTop
        (𝓝 (∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level))) ∧
    Tendsto (fun m => avg (N m) fun o => ∑ u, (N m).S o u *
      arrayMean β (N m) ![o, u] fun R => ((R 0 (rowPair 0) : ℝ) - R 1 (rowPair 0)) ^ 2) atTop
        (𝓝 0) := by
  have hβ0 : 0 < β := by linarith
  have e1 : ∀ m, (avg (N m) fun o => arrayMean β (N m) ![o] fun R => (R 0 (rowPair 0) : ℝ) ^ 2) =
      annMean β (N m) fun ρ : Fin 2 → Spin (N m) =>
        sqNorm (N m) (act (N m).S (spinProd (N m) (ρ 0) (ρ 1))) := by
    intro m
    have h : ∀ o : Site (N m), arrayMean β (N m) ![o] (fun R => (R 0 (rowPair 0) : ℝ) ^ 2) =
        annMean β (N m) fun ρ : Fin 2 → Spin (N m) =>
          act (N m).S (spinProd (N m) (ρ 0) (ρ 1)) o ^ 2 :=
      fun o => arrayMean_pair β (N m) ![o] fun v => v 0 ^ 2
    simp only [h]
    rw [annMean_avg]; rfl
  have e2 : ∀ m, (avg (N m) fun o => ∑ u, (N m).S o u *
      arrayMean β (N m) ![o, u] fun R => ((R 0 (rowPair 0) : ℝ) - R 1 (rowPair 0)) ^ 2) =
      annMean β (N m) fun ρ : Fin 2 → Spin (N m) => edgeSq (N m) (spinProd (N m) (ρ 0) (ρ 1)) := by
    intro m
    have h : ∀ o u : Site (N m), arrayMean β (N m) ![o, u]
        (fun R => ((R 0 (rowPair 0) : ℝ) - R 1 (rowPair 0)) ^ 2) =
        annMean β (N m) fun ρ : Fin 2 → Spin (N m) => (act (N m).S (spinProd (N m) (ρ 0) (ρ 1)) o -
          act (N m).S (spinProd (N m) (ρ 0) (ρ 1)) u) ^ 2 :=
      fun o u => arrayMean_pair β (N m) ![o, u] fun v => (v 0 - v 1) ^ 2
    simp only [h, ← annMean_mul]
    simp only [← annMean_sum]
    rw [annMean_avg]; rfl
  simp only [e1, e2]
  constructor
  · have h := moment_tendsto C hβ0 hμ hN
    refine h.congr_dist ?_
    refine Metric.tendsto_atTop'.mpr fun τ hτ => ?_
    obtain ⟨b, hb, h1⟩ := sync_mean C hβ hμ (τ := τ / 2) (by positivity)
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hN b hb)
    refine ⟨m₀, fun m hm => ?_⟩
    have h2 := (h1 (N m) (hm₀ m hm.le)).2
    rw [Real.dist_eq, sub_zero, Real.dist_eq, abs_abs, abs_sub_comm]
    linarith
  · refine Metric.tendsto_atTop'.mpr fun τ hτ => ?_
    obtain ⟨b, hb, h1⟩ := sync_mean C hβ hμ (τ := τ / 2) (by positivity)
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hN b hb)
    refine ⟨m₀, fun m hm => ?_⟩
    have h2 := (h1 (N m) (hm₀ m hm.le)).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (annMean_nonneg fun ρ => edgeSq_nonneg _ _)]
    linarith

end SpinGlass
