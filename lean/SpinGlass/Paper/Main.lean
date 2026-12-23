-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.FinLaw
public import SpinGlass.Proofs.FinTorus
public import SpinGlass.Proofs.FinVar

/-! Theorem 1.1. The hypothesis `C : Cited` contains 16 public results of cited papers and no
step of this paper, see `SpinGlass/Defs/NetworkInputs.lean`. One of them, [Goel, Theorem 2.1],
is from an earlier public paper of the same author. The measure `μ` is the Parisi measure of
the zero-field SK model with covariance `β²s²/2`, `signedLaw μ` is the law of `R_*`, and
`samplingMean μ Φ` is `𝔼 Φ(𝒬_*)`.

Convergence in law is tested by all continuous functions. The arrays lie in the compact
space `Arr` and their laws in the compact space `ProbabilityMeasure Arr`, so these
functions are bounded. Replica number `a` of the paper has the label `a - 1`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace SpinGlass

/-- The objects of Theorem 1.1 exist. For every `β > 0` there is exactly one Parisi measure. For
every probability `ν` on `[0,1]` there are finite-level cascades whose measures tend to `ν`, the
laws of their arrays and of their random sampling laws converge, and for a measure with finitely
many levels the limit is its own cascade. So `cascadeLaw` and `samplingMean` are the limits which
their definitions name. The uniqueness and the limit of the laws of the arrays are themselves parts
of `Cited`. Hypotheses: `Cited` (16 public results, one of them from an earlier paper of the same
author). -/
theorem cascade_exists (C : Cited) :
    (∀ β : ℝ, 0 < β → ∃! μ, IsParisiMeasure β μ) ∧
    ∀ ν : ProbabilityMeasure Level, (toward ν).NeBot ∧
      Tendsto FiniteLevels.law (toward ν) (𝓝 (cascadeLaw ν)) ∧
      (∀ Φ : ProbabilityMeasure Arr → ℝ, Continuous Φ →
        Tendsto (fun c : FiniteLevels => ∫ e, Φ (addSigns (c.quenched e)) ∂FiniteLevels.envLaw)
          (toward ν) (𝓝 (samplingMean ν Φ))) ∧
      ∀ c : FiniteLevels, c.measure = ν → cascadeLaw ν = c.law := by
  refine ⟨fun β h => (C.parisiFormula β h).1, fun ν => ⟨toward_neBot ν,
    (C.cascadeReconstruction ν).1, sampling_limit C ν, fun c hc => ?_⟩⟩
  have hle : pure c ≤ toward ν := by
    rw [toward, ← Filter.map_le_iff_le_comap, Filter.map_pure, hc]
    exact pure_le_nhds ν
  exact tendsto_nhds_unique ((C.cascadeReconstruction ν).1.mono_left hle) (tendsto_pure_nhds _ c)

section
variable {β : ℝ} {μ : ProbabilityMeasure Level}

/-- Theorem 1.1, first sentence. At a uniform root `o`, `R_o` converges in law to `R_*`
and `𝒬_o` converges in distribution to `𝒬_*`.
Hypotheses: `1 < β`, `μ` is the Parisi measure, the largest entry of `S` tends to zero along the networks, and `Cited` (16 public
results, one of them from an earlier paper of the same author). -/
theorem uniform_root (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (N : ℕ → Network) (hN : diffuse N) :
    (∀ F : Arr → ℝ, Continuous F →
      Tendsto (fun m => avg (N m) fun o => arrayMean β (N m) ![o] fun R => F (R 0)) atTop
        (𝓝 (∫ r, F r ∂(signedLaw μ : Measure Arr)))) ∧
    ∀ Φ : ProbabilityMeasure Arr → ℝ, Continuous Φ →
      Tendsto (fun m => avg (N m) fun o => lawMean β (N m) ![o] fun q => Φ (q 0)) atTop
        (𝓝 (samplingMean μ Φ)) := by
  refine ⟨root_array C hβ hμ N hN, fun Φ hΦ => ?_⟩
  have key : ∀ (m : ℕ) (g : (Fin 1 → Site (N m)) → ℝ),
      ∑ y, (1 / ((N m).n : ℝ)) * g y = avg (N m) fun o => g ![o] := fun m g => by
    rw [avg, Finset.sum_div, ← (Equiv.funUnique (Fin 1) (Site (N m))).symm.sum_comp]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [show (Equiv.funUnique (Fin 1) (Site (N m))).symm o = ![o] from funext fun i => by
      fin_cases i; rfl]
    ring
  have h := law_limit C (β := β) (μ := μ) N (s := 1) (fun m _ => 1 / ((N m).n : ℝ))
    (fun m _ => by positivity) (fun m => by
      have := key m fun _ => 1
      simp only [mul_one] at this
      rw [this, avg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        div_self (by exact_mod_cast (N m).positive.ne')])
    (fun F hF => by
      simp only [key]
      exact root_array C hβ hμ N hN (fun r => F fun _ => r) (hF.comp (by fun_prop)) |>.congr
        fun m => by
          refine congrArg (avg (N m)) (funext fun o => ?_)
          refine congrArg (arrayMean β (N m) ![o]) (funext fun R => congrArg F (funext fun i => ?_))
          fin_cases i; rfl)
    (fun q => Φ (q 0)) (hΦ.comp (continuous_apply 0))
  simpa only [key] using h

/-- Theorem 1.1, second sentence. At `s` sites reached from a uniform root by at most `D`
steps of the `S`-walk, the arrays converge jointly to copies of the same array, and the
conditional laws converge jointly to copies of the same random law.
Hypotheses: `1 < β`, `μ` is the Parisi measure, the largest entry of `S` tends to zero along the networks, and `Cited` (16 public
results, one of them from an earlier paper of the same author). -/
theorem bounded_walks (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (N : ℕ → Network) (hN : diffuse N) (s D : ℕ)
    (w : ∀ m, Selection (N m) s) (hw : ∀ m, Walks (N m) D (w m)) :
    (∀ F : (Fin s → Arr) → ℝ, Continuous F →
      Tendsto (fun m => ∑ x, w m x * arrayMean β (N m) x F) atTop
        (𝓝 (∫ r, F (fun _ => r) ∂(signedLaw μ : Measure Arr)))) ∧
    ∀ Φ : (Fin s → ProbabilityMeasure Arr) → ℝ, Continuous Φ →
      Tendsto (fun m => ∑ x, w m x * lawMean β (N m) x Φ) atTop
        (𝓝 (samplingMean μ fun q => Φ fun _ => q)) := by
  have h0 : ∀ m y, 0 ≤ w m y := fun m y => by
    obtain ⟨p, hp, -, hw', -⟩ := hw m
    rw [hw']
    exact div_nonneg (Finset.sum_nonneg fun x _ => hp x y) (Nat.cast_nonneg _)
  have h1 : ∀ m, ∑ y, w m y = 1 := fun m => by
    obtain ⟨p, -, hp, hw', -⟩ := hw m
    simp only [hw', avg]
    rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl fun x _ => hp x, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self (by exact_mod_cast (N m).positive.ne')]
  exact ⟨walk_arrays C hβ hμ N hN s D w hw,
    law_limit C N w h0 h1 (walk_arrays C hβ hμ N hN s D w hw)⟩

/-- Theorem 1.1, tori. The same at deterministic sites with mutual graph distances at most
`D`, uniformly in the side length `L ≥ 3` and in the sites, as `d → ∞`.
Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (16 public
results, one of them from an earlier paper of the same author). -/
theorem torus_sites (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) (s D : ℕ) :
    (∀ F : (Fin s → Arr) → ℝ, Continuous F → ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ,
      ∀ d (hd : 0 < d) L (hL : 3 ≤ L), d₀ ≤ d →
        ∀ x : Fin s → Site (torus d L hd hL), Near (torus d L hd hL) D x →
          |arrayMean β (torus d L hd hL) x F -
            ∫ r, F (fun _ => r) ∂(signedLaw μ : Measure Arr)| ≤ ε) ∧
    ∀ Φ : (Fin s → ProbabilityMeasure Arr) → ℝ, Continuous Φ → ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ,
      ∀ d (hd : 0 < d) L (hL : 3 ≤ L), d₀ ≤ d →
        ∀ x : Fin s → Site (torus d L hd hL), Near (torus d L hd hL) D x →
          |lawMean β (torus d L hd hL) x Φ - samplingMean μ fun q => Φ fun _ => q| ≤ ε := by
  constructor
  · intro F hF ε hε
    by_contra hcon
    push Not at hcon
    choose d hd L hL hd₀ x hx hbad using hcon
    have hlim : Tendsto d atTop atTop := tendsto_atTop_mono hd₀ tendsto_id
    have h := near_arrays C hβ hμ (fun m => torus (d m) (L m) (hd m) (hL m))
      (torus_diffuse d L hd hL hlim) (fun m => torus_homogeneous _ _ _ _) s D x hx F hF
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 h ε hε)
    exact absurd (hm m le_rfl).le (not_le.2 (by simpa [Real.dist_eq] using hbad m))
  · intro Φ hΦ ε hε
    by_contra hcon
    push Not at hcon
    choose d hd L hL hd₀ x hx hbad using hcon
    have hlim : Tendsto d atTop atTop := tendsto_atTop_mono hd₀ tendsto_id
    classical
    have h := law_limit C (β := β) (μ := μ) (fun m => torus (d m) (L m) (hd m) (hL m)) (s := s)
      (fun m y => if y = x m then 1 else 0) (fun m y => by split_ifs <;> norm_num)
      (fun m => by simp) (fun F hF => by
        simpa using near_arrays C hβ hμ (fun m => torus (d m) (L m) (hd m) (hL m))
          (torus_diffuse d L hd hL hlim) (fun m => torus_homogeneous _ _ _ _) s D x hx F hF) Φ hΦ
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 h ε hε)
    exact absurd (hm m le_rfl).le (not_le.2 (by simpa [Real.dist_eq] using hbad m))

/-- Theorem 1.1, tori, infinite volume first. For each `i` let the side lengths `L i j ≥ 3` of boxes of dimension `d i` tend to infinity along a sequence on which the laws at the sites `x i j`, with mutual graph distances at most `D`, converge, `z i` being the mean of the test function in the limit. Then `z i` tends
to the mean under the cascade as `d i → ∞`. This holds along any such subsequences.
Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (16 public
results, one of them from an earlier paper of the same author). -/
theorem volume_first (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) (s D : ℕ)
    (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) (hlim : Tendsto d atTop atTop)
    (L : ℕ → ℕ → ℕ) (hL : ∀ i j, 3 ≤ L i j) (hvol : ∀ i, Tendsto (L i) atTop atTop)
    (x : ∀ i j, Fin s → Site (torus (d i) (L i j) (hd i) (hL i j)))
    (hx : ∀ i j, Near (torus (d i) (L i j) (hd i) (hL i j)) D (x i j)) :
    (∀ F : (Fin s → Arr) → ℝ, Continuous F → ∀ z : ℕ → ℝ,
      (∀ i, Tendsto (fun j => arrayMean β (torus (d i) (L i j) (hd i) (hL i j)) (x i j) F)
        atTop (𝓝 (z i))) →
      Tendsto z atTop (𝓝 (∫ r, F (fun _ => r) ∂(signedLaw μ : Measure Arr)))) ∧
    ∀ Φ : (Fin s → ProbabilityMeasure Arr) → ℝ, Continuous Φ → ∀ z : ℕ → ℝ,
      (∀ i, Tendsto (fun j => lawMean β (torus (d i) (L i j) (hd i) (hL i j)) (x i j) Φ)
        atTop (𝓝 (z i))) →
      Tendsto z atTop (𝓝 (samplingMean μ fun q => Φ fun _ => q)) := by
  constructor
  · intro F hF z hz
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨d₀, h₀⟩ := (torus_sites C hβ hμ s D).1 F hF (ε / 2) (half_pos hε)
    obtain ⟨i₀, hi₀⟩ := (tendsto_atTop.1 hlim d₀).exists_forall_of_atTop
    refine ⟨i₀, fun i hi => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    rw [Real.dist_eq]
    exact le_of_tendsto (((hz i).sub_const _).abs)
      (Eventually.of_forall fun j => h₀ (d i) (hd i) (L i j) (hL i j) (hi₀ i hi) (x i j) (hx i j))
  · intro Φ hΦ z hz
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨d₀, h₀⟩ := (torus_sites C hβ hμ s D).2 Φ hΦ (ε / 2) (half_pos hε)
    obtain ⟨i₀, hi₀⟩ := (tendsto_atTop.1 hlim d₀).exists_forall_of_atTop
    refine ⟨i₀, fun i hi => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    rw [Real.dist_eq]
    exact le_of_tendsto (((hz i).sub_const _).abs)
      (Eventually.of_forall fun j => h₀ (d i) (hd i) (L i j) (hL i j) (hi₀ i hi) (x i j) (hx i j))

/-- Theorem 1.1, the limiting absolute overlap. Its law is `μ`, with support `[0,Q]` and `0 < Q <
1`. The support is itself a part of `Cited`, `FullSupport`. Hypotheses: `1 < β`, `μ` is the Parisi
measure, and `Cited` (16 public results, one of them from an earlier paper of the same author). -/
theorem absolute_overlap (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) :
    (signedLaw μ : Measure Arr).map (fun r => magnitude (r (rowPair 0))) = (μ : Measure Level) ∧
    ∃ Q : Level, 0 < (Q : ℝ) ∧ (Q : ℝ) < 1 ∧
      (μ : Measure Level).support = {q : Level | (q : ℝ) ∈ Set.Icc 0 (Q : ℝ)} := by
  refine ⟨marginal_law C hβ hμ, ?_⟩
  obtain ⟨q, -, -, h0, h1, -, -, -, -, -, hs⟩ := C.fullSupport β hβ μ hμ
  refine ⟨q, h0, h1, ?_⟩
  rw [hs]
  exact Set.ext fun s => ⟨fun h => ⟨s.2.1, h⟩, fun h => h.2⟩

/-- Theorem 1.1, ultrametricity: `|R_*^{ac}| ≥ min (|R_*^{ab}|, |R_*^{bc}|)` for all triples of different replicas at once, almost surely.
Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (16 public
results, one of them from an earlier paper of the same author). -/
theorem ultrametric (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) :
    ∀ᵐ r ∂(signedLaw μ : Measure Arr), ∀ a b c : ℕ, a ≠ b → b ≠ c → a ≠ c →
      min |entry r a b| |entry r b c| ≤ |entry r a c| := by
  filter_upwards [(signed_identities C hβ hμ).2] with r hr a b c hab hbc hac
  have hsymm : ∀ i j : ℕ, i ≠ j → entry r i j = entry r j i := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · simp [entry, h, h.not_gt]
    · simp [entry, h, h.not_gt]
  have h := (hr b a c hab.symm hbc hac).1
  rwa [hsymm b a hab.symm] at h

/-- Theorem 1.1, the conditional law. Given the signed array on the first `l ≥ 2` samples,
the law of `|R_*^{1,l+1}|` is `(1/l) μ + (1/l) ∑_{a=2}^l δ_{|R_*^{1a}|}`. The pair of
samples `1` and `l+1` is `rowPair (l-1)`, the pairs of samples `1` and `a`, `2 ≤ a ≤ l`, are
`rowPair 0, …, rowPair (l-2)`.
Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (16 public
results, one of them from an earlier paper of the same author). -/
theorem conditional_overlap (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (l : ℕ) (hl : 2 ≤ l) :
    ∀ᵐ r ∂(signedLaw μ : Measure Arr),
      condDistrib (fun r : Arr => magnitude (r (rowPair (l - 1)))) (past l)
          (signedLaw μ : Measure Arr) (past l r) =
        (l : ℝ≥0∞)⁻¹ • ((μ : Measure Level) +
          ∑ a ∈ Finset.range (l - 1), Measure.dirac (magnitude (r (rowPair a)))) := by
  exact conditional_law C hβ hμ l (by omega)

/-- Theorem 1.1, the variance over a uniform root and the disorder, for a bounded Borel function `f`
that is continuous on `[0,1]` at `μ`-almost every point (`VarianceTest`). The limit is `Var_μ(f) / 3`.
Hypotheses: `1 < β`, `μ` is the Parisi measure, the largest entry of `S` tends to zero along the networks, and `Cited` (16 public
results, one of them from an earlier paper of the same author). -/
theorem variance_root (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (N : ℕ → Network) (hN : diffuse N) (f : ℝ → ℝ) (hf : VarianceTest μ f) :
    Tendsto (fun m => variance (fun z : Site (N m) × Noise (N m) => pairMean β (N m) f z.1 z.2)
      ((rootLaw (N m)).prod (noiseLaw (N m)))) atTop (𝓝 (thirdVariance μ f)) := by
  obtain ⟨h1, h2⟩ := pair_moments C hβ hμ N (fun m _ => 1 / ((N m).n : ℝ))
    (fun m _ => by positivity) (fun m => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
        div_self (by exact_mod_cast (N m).positive.ne')])
    (fun F hF => (root_array C hβ hμ N hN F hF).congr fun m => by
      rw [avg, Finset.sum_div]
      exact Finset.sum_congr rfl fun o _ => by ring) f hf
  have h := h2.sub (h1.pow 2)
  rw [show thirdVariance μ f = ((∫ q, f q ^ 2 ∂(μ : Measure Level)) / 3 +
    2 / 3 * (∫ q, f q ∂(μ : Measure Level)) ^ 2) - (∫ q, f q ∂(μ : Measure Level)) ^ 2 by
      rw [thirdVariance]; ring]
  refine h.congr fun m => ?_
  rw [variance_rooted β (N m) hf.1 hf.2.1.choose_spec, avg, avg, Finset.sum_div, Finset.sum_div]
  congr 1
  · exact Finset.sum_congr rfl fun o _ => by ring
  · congr 1
    exact Finset.sum_congr rfl fun o _ => by ring

/-- Theorem 1.1, last sentence. On tori the root is fixed and the variance is over the disorder alone, for the same functions `f` (`VarianceTest`). For `d → ∞` the limit is again `Var_μ(f) / 3`, uniformly in the side length `L ≥ 3` and the root.
Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (16 public
results, one of them from an earlier paper of the same author). -/
theorem variance_torus (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (f : ℝ → ℝ) (hf : VarianceTest μ f) (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d (hd : 0 < d) L (hL : 3 ≤ L), d₀ ≤ d → ∀ x : Site (torus d L hd hL),
      |variance (pairMean β (torus d L hd hL) f x) (noiseLaw (torus d L hd hL)) -
        thirdVariance μ f| ≤ ε := by
  by_contra hcon
  push Not at hcon
  choose d hd L hL hd₀ x hbad using hcon
  have hlim : Tendsto d atTop atTop := tendsto_atTop_mono hd₀ tendsto_id
  classical
  obtain ⟨h1, h2⟩ := pair_moments C hβ hμ (fun m => torus (d m) (L m) (hd m) (hL m))
    (fun m y => if y = x m then 1 else 0) (fun m y => by split_ifs <;> norm_num)
    (fun m => by simp) (fun F hF => by
      have h := near_arrays C hβ hμ (fun m => torus (d m) (L m) (hd m) (hL m))
        (torus_diffuse d L hd hL hlim) (fun m => torus_homogeneous _ _ _ _) 1 0
        (fun m => ![x m]) (fun m i j => ⟨0, le_rfl, by
          rw [Subsingleton.elim i j]; simp [step]⟩) (fun R => F (R 0))
        (hF.comp (continuous_apply 0))
      simpa using h) f hf
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1 h2
  have h := h2.sub (h1.pow 2)
  rw [show ((∫ q, f q ^ 2 ∂(μ : Measure Level)) / 3 +
    2 / 3 * (∫ q, f q ∂(μ : Measure Level)) ^ 2) - (∫ q, f q ∂(μ : Measure Level)) ^ 2 =
      thirdVariance μ f by rw [thirdVariance]; ring] at h
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 h ε hε
  refine absurd (hm m le_rfl).le (not_le.2 ?_)
  rw [Real.dist_eq, ← variance_fixed β _ hf.1 hf.2.1.choose_spec (x m)]
  exact hbad m

end
end SpinGlass
