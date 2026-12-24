-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.FinDefs

/-! Limits of means on a compact space are decided on a generating set. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

private theorem exists_inv_add_one_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ k ≥ N, 1 / ((k : ℝ) + 1) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun k hk => ?_⟩
  have h1 : 1 / δ < (k : ℝ) + 1 := by
    have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  have h2 : 1 < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp h1
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr (by rw [mul_comm]; exact h2)

private theorem tendsto_of_approx {X γ : Type*} [TopologicalSpace X] [CompactSpace X]
    {q : Filter γ} (T : γ → C(X, ℝ) →ₗ[ℝ] ℝ) (hT : ∀ i u, |T i u| ≤ ‖u‖)
    {f : C(X, ℝ)} {g : ℕ → C(X, ℝ)} {z : ℕ → ℝ} {z₀ : ℝ}
    (hgn : ∀ n, ‖f - g n‖ < 1 / ((n : ℝ) + 1))
    (hz₀ : Tendsto z atTop (𝓝 z₀))
    (hTlim : ∀ n, Tendsto (fun i => T i (g n)) q (𝓝 (z n))) :
    Tendsto (fun i => T i f) q (𝓝 z₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨N₁, hN₁⟩ := exists_inv_add_one_lt hε3
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hz₀) (ε / 3) hε3
  let n := max N₁ N₂
  have hn1 : 1 / ((n : ℝ) + 1) < ε / 3 := hN₁ n (le_max_left _ _)
  have hn2 : |z n - z₀| < ε / 3 := by
    simpa only [Real.dist_eq] using hN₂ n (le_max_right _ _)
  filter_upwards [Metric.tendsto_nhds.mp (hTlim n) (ε / 3) hε3] with i hi
  rw [Real.dist_eq] at hi ⊢
  have h1 : |T i f - T i (g n)| ≤ ‖f - g n‖ := by
    rw [← map_sub]
    exact hT i (f - g n)
  have h2 : ‖f - g n‖ < ε / 3 := lt_trans (hgn n) hn1
  have h3 : |T i f - z₀| ≤ |T i f - T i (g n)| + |T i (g n) - z₀| := abs_sub_le _ _ _
  have h4 : |T i (g n) - z₀| ≤ |T i (g n) - z n| + |z n - z₀| := abs_sub_le _ _ _
  linarith

/-- Two families of means on a compact space with the same limits for all finite products of
functions `e a` that separate the points have the same limits for all continuous functions. -/
theorem same_limit {X ι κ α : Type*} [TopologicalSpace X] [CompactSpace X]
    (e : α → C(X, ℝ)) (he : ∀ x y : X, x ≠ y → ∃ a, e a x ≠ e a y)
    {l : Filter ι} {l' : Filter κ} (M : ι → C(X, ℝ) →ₗ[ℝ] ℝ) (M' : κ → C(X, ℝ) →ₗ[ℝ] ℝ)
    (hM : ∀ i f, |M i f| ≤ ‖f‖) (hM' : ∀ i f, |M' i f| ≤ ‖f‖)
    (h : ∀ (m : ℕ) (a : Fin m → α), ∃ z, Tendsto (fun i => M i (∏ j, e (a j))) l (𝓝 z) ∧
      Tendsto (fun i => M' i (∏ j, e (a j))) l' (𝓝 z)) (f : C(X, ℝ)) :
    ∃ z, Tendsto (fun i => M i f) l (𝓝 z) ∧ Tendsto (fun i => M' i f) l' (𝓝 z) := by
  let Good : C(X, ℝ) → Prop := fun u =>
    ∃ z, Tendsto (fun i => M i u) l (𝓝 z) ∧ Tendsto (fun i => M' i u) l' (𝓝 z)
  let A : Subalgebra ℝ C(X, ℝ) := Algebra.adjoin ℝ (Set.range e)
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨a, ha⟩ := he x y hxy
    exact ⟨e a, ⟨e a, Algebra.subset_adjoin (Set.mem_range_self a), rfl⟩, ha⟩
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hf_clos : f ∈ closure (A : Set C(X, ℝ)) := by
    have : f ∈ A.topologicalClosure := by
      rw [hA_dense]
      simp
    exact this
  have hprod : ∀ g ∈ Submonoid.closure (Set.range e), Good g := by
    intro g hg
    obtain ⟨L, hL, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
    clear hg
    suffices ∃ (m : ℕ) (a : Fin m → α), L.prod = ∏ j, e (a j) by
      obtain ⟨m, a, hLprod⟩ := this
      rw [hLprod]
      exact h m a
    induction L with
    | nil =>
      refine ⟨0, Fin.elim0, ?_⟩
      simp
    | cons y ys ih =>
      obtain ⟨a₀, ha₀⟩ := hL y (by simp)
      obtain ⟨m, a, hys⟩ := ih fun z hz => hL z (by simp [hz])
      refine ⟨m + 1, Fin.cons a₀ a, ?_⟩
      rw [List.prod_cons, Fin.prod_univ_succ, Fin.cons_zero, ha₀, hys]
      simp only [Fin.cons_succ]
  have hzero : Good 0 :=
    ⟨0, by simpa only [map_zero] using tendsto_const_nhds,
      by simpa only [map_zero] using tendsto_const_nhds⟩
  have hadd : ∀ g₁ g₂, Good g₁ → Good g₂ → Good (g₁ + g₂) := by
    intro g₁ g₂ ⟨z₁, hz₁, hz₁'⟩ ⟨z₂, hz₂, hz₂'⟩
    exact ⟨z₁ + z₂, by simpa only [map_add] using hz₁.add hz₂,
      by simpa only [map_add] using hz₁'.add hz₂'⟩
  have hsmul : ∀ (c : ℝ) g, Good g → Good (c • g) := by
    intro c g ⟨z, hz, hz'⟩
    exact ⟨c * z, by simpa only [map_smul, smul_eq_mul] using hz.const_mul c,
      by simpa only [map_smul, smul_eq_mul] using hz'.const_mul c⟩
  have hA_good : ∀ g ∈ A, Good g := by
    intro g hg
    have hg' : g ∈ Submodule.span ℝ (Submonoid.closure (Set.range e) : Set C(X, ℝ)) := by
      rw [← Algebra.adjoin_eq_span]
      exact hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem g hg => exact hprod g hg
    | zero => exact hzero
    | add g₁ g₂ _ _ h₁ h₂ => exact hadd g₁ g₂ h₁ h₂
    | smul c g _ hg => exact hsmul c g hg
  by_cases hbot : l = ⊥ ∧ l' = ⊥
  · exact ⟨0, by rw [hbot.1]; exact tendsto_bot, by rw [hbot.2]; exact tendsto_bot⟩
  have happrox : ∀ n : ℕ, ∃ g, Good g ∧ ‖f - g‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hf_clos _ hpos
    exact ⟨g, hA_good g hgA, by rw [← dist_eq_norm]; exact hdist⟩
  choose g hg_good hgn using happrox
  dsimp only [Good] at hg_good
  choose z hzn hzn' using hg_good
  have hz_dist : ∀ n m, |z n - z m| ≤ ‖g n - g m‖ := by
    intro n m
    rcases not_and_or.mp hbot with hl | hl'
    · haveI : l.NeBot := ⟨hl⟩
      exact le_of_tendsto ((continuous_abs.tendsto _).comp ((hzn n).sub (hzn m)))
        (Eventually.of_forall fun i => by
          dsimp only [Function.comp_apply]
          rw [← map_sub]
          exact hM i (g n - g m))
    · haveI : l'.NeBot := ⟨hl'⟩
      exact le_of_tendsto ((continuous_abs.tendsto _).comp ((hzn' n).sub (hzn' m)))
        (Eventually.of_forall fun i => by
          dsimp only [Function.comp_apply]
          rw [← map_sub]
          exact hM' i (g n - g m))
  have hnorm_sub : ∀ m n, ‖g m - g n‖ ≤ ‖f - g n‖ + ‖f - g m‖ := by
    intro m n
    have heq : g m - g n = (f - g n) - (f - g m) := by abel
    rw [heq]
    exact norm_sub_le (f - g n) (f - g m)
  have hz_cauchy : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_inv_add_one_lt (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    calc |z m - z n|
        ≤ ‖g m - g n‖ := hz_dist m n
      _ ≤ ‖f - g n‖ + ‖f - g m‖ := hnorm_sub m n
      _ < 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1) := add_lt_add (hgn n) (hgn m)
      _ < ε / 2 + ε / 2 := add_lt_add (hN n hn) (hN m hm)
      _ = ε := add_halves ε
  obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hz_cauchy
  exact ⟨z₀, tendsto_of_approx M hM hgn hz₀ hzn, tendsto_of_approx M' hM' hgn hz₀ hzn'⟩

end SpinGlass
