-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Paper.Main
public import SpinGlass.Proofs.PairGap

/-! Three sentences of the abstract: regular graphs of diverging degree are a special case,
the disorder does not average out, and the pair estimate, Proposition 5.1. The hypothesis
`C : Cited` contains 13 public results of cited papers and no step of this paper. One of them,
[Goel, Theorem 2.1], is from an earlier public paper of the same author. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace SpinGlass

open Classical in
/-- The network of a simple graph in which every site has `D ≥ 1` neighbors: `S_xy = 1/D` on
each edge. -/
def regularNetwork {n D : ℕ} (hn : 0 < n) (hD : 0 < D) (G : SimpleGraph (Fin n))
    (hG : ∀ x, (Finset.univ.filter fun y => G.Adj x y).card = D) : Network where
  n := n
  positive := hn
  S x y := if G.Adj x y then 1 / (D : ℝ) else 0
  nonneg x y := by split_ifs <;> positivity
  symm x y := by simp only [G.adj_comm x]
  row x := by
    rw [← Finset.sum_filter, Finset.sum_const, hG, nsmul_eq_mul]
    have : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp

section
variable {β : ℝ} {μ : ProbabilityMeasure Level}

/-- Regular graphs of diverging degree. Theorem 1.1, first sentence, holds along every sequence of
simple graphs in which every site has `D m ≥ 1` neighbors, if `D m → ∞`. Apart from being positive,
nothing is assumed about the number of sites, and nothing about the geometry. `N m` is the network
of the graph `G m`: the two clauses give all its entries. Hypotheses: `1 < β`, `μ` is the Parisi
measure, and `Cited` (13 public results, one of them from an earlier paper of the same author). -/
theorem regular_graphs (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (n D : ℕ → ℕ) (hn : ∀ m, 0 < n m) (hD : ∀ m, 0 < D m) (hlim : Tendsto D atTop atTop)
    (G : ∀ m, SimpleGraph (Fin (n m)))
    (hG : ∀ m x, ({y | (G m).Adj x y} : Set (Fin (n m))).ncard = D m) :
    ∃ N : ℕ → Network, (∀ m, ∃ h : (N m).n = n m, ∀ x y,
        ((G m).Adj (Fin.cast h x) (Fin.cast h y) → (N m).S x y = 1 / (D m : ℝ)) ∧
        (¬(G m).Adj (Fin.cast h x) (Fin.cast h y) → (N m).S x y = 0)) ∧ diffuse N ∧
      (∀ F : Arr → ℝ, Continuous F →
        Tendsto (fun m => avg (N m) fun o => arrayMean β (N m) ![o] fun R => F (R 0)) atTop
          (𝓝 (∫ r, F r ∂(signedLaw μ : Measure Arr)))) ∧
      ∀ Φ : ProbabilityMeasure Arr → ℝ, Continuous Φ →
        Tendsto (fun m => avg (N m) fun o => lawMean β (N m) ![o] fun q => Φ (q 0)) atTop
          (𝓝 (samplingMean μ Φ)) := by
  classical
  have hG' : ∀ m x, (Finset.univ.filter fun y => (G m).Adj x y).card = D m := fun m x => by
    rw [← hG m x, Set.ncard_eq_toFinset_card']
    congr 1
    ext y
    simp
  let N : ℕ → Network := fun m => regularNetwork (hn m) (hD m) (G m) (hG' m)
  have hN : diffuse N := fun ε hε => by
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    filter_upwards [hlim.eventually_ge_atTop k] with m hm x y
    have h1 : 1 / ε < (D m : ℝ) := hk.trans_le (by exact_mod_cast hm)
    have h2 : 1 / (D m : ℝ) ≤ ε := by
      rw [div_le_iff₀ (by exact_mod_cast hD m)]
      rw [div_lt_iff₀ hε] at h1
      linarith
    change (if (G m).Adj x y then 1 / (D m : ℝ) else 0) ≤ ε
    split_ifs
    · exact h2
    · exact hε.le
  exact ⟨N, fun m => ⟨rfl, fun x y => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩⟩, hN,
    uniform_root C hβ hμ N hN⟩

/-- The disorder does not average out. The variance, over a uniform root and the disorder, of the
mean `⟨|R^{12}|⟩` of the absolute overlap over two independent samples tends to `Var_μ / 3`, and
this is positive. The limit is along networks for which the largest entry of `S` tends to zero.
Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (13 public results, one of them from an
earlier paper of the same author). -/
theorem not_self_averaging (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) :
    0 < thirdVariance μ (fun s => s) ∧
    ∀ N : ℕ → Network, diffuse N →
      Tendsto (fun m => variance (fun z : Site (N m) × Noise (N m) =>
          pairMean β (N m) (fun s => s) z.1 z.2)
        ((rootLaw (N m)).prod (noiseLaw (N m)))) atTop (𝓝 (thirdVariance μ fun s => s)) := by
  constructor
  · obtain ⟨-, Q, hQ, -, hs⟩ := absolute_overlap C hβ hμ
    set m : ℝ := ∫ q : Level, (q : ℝ) ∂(μ : Measure Level) with hm
    have hb : ∀ q : Level, |(q : ℝ)| ≤ 1 := fun q => abs_le.2 ⟨by linarith [q.2.1], q.2.2⟩
    have h1 : Integrable (fun q : Level => (q : ℝ)) (μ : Measure Level) :=
      .of_bound (by fun_prop) 1 (.of_forall fun q => by simpa using hb q)
    have h2 : Integrable (fun q : Level => (q : ℝ) ^ 2) (μ : Measure Level) :=
      .of_bound (by fun_prop) 1 (.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb q))
    have h3 : ∫ q : Level, ((q : ℝ) - m) ^ 2 ∂(μ : Measure Level) =
        ∫ q : Level, (q : ℝ) ^ 2 ∂(μ : Measure Level) - m ^ 2 := by
      have h4 : ∀ q : Level, ((q : ℝ) - m) ^ 2 = (q : ℝ) ^ 2 - 2 * m * q + m ^ 2 := fun q => by ring
      simp only [h4]
      rw [integral_add (f := fun q : Level => (q : ℝ) ^ 2 - 2 * m * q) (g := fun _ => m ^ 2)
          (h2.sub (h1.const_mul _)) (integrable_const _),
        integral_sub (f := fun q : Level => (q : ℝ) ^ 2) (g := fun q : Level => 2 * m * q)
          h2 (h1.const_mul _), integral_const_mul, ← hm]
      simp
      ring
    have h5 : 0 < ∫ q : Level, ((q : ℝ) - m) ^ 2 ∂(μ : Measure Level) := by
      refine (integral_nonneg fun q => sq_nonneg _).lt_of_ne fun h0 => ?_
      have hcont : Continuous fun q : Level => ((q : ℝ) - m) ^ 2 := by fun_prop
      have hint : Integrable (fun q : Level => ((q : ℝ) - m) ^ 2) (μ : Measure Level) := by
        refine ((h2.sub (h1.const_mul (2 * m))).add (integrable_const (m ^ 2))).congr
          (.of_forall fun q => ?_)
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      have hzero := (integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg _) hint).1 h0.symm
      have hopen : IsOpen {q : Level | ((q : ℝ) - m) ^ 2 ≠ 0} := isOpen_ne_fun hcont continuous_const
      have hnull : (μ : Measure Level) {q : Level | ((q : ℝ) - m) ^ 2 ≠ 0} = 0 := hzero
      have hall : ∀ q ∈ (μ : Measure Level).support, (q : ℝ) = m := fun q hq => by
        by_contra hne
        have hmem : {q : Level | ((q : ℝ) - m) ^ 2 ≠ 0} ∈ 𝓝 q :=
          hopen.mem_nhds (pow_ne_zero 2 (sub_ne_zero.2 hne))
        exact absurd hnull ((Measure.mem_support_iff_forall q).1 hq _ hmem).ne'
      have hz := hall ⟨0, le_rfl, zero_le_one⟩ (by rw [hs]; exact ⟨le_rfl, hQ.le⟩)
      have hq := hall Q (by rw [hs]; exact ⟨hQ.le, le_rfl⟩)
      have hz' : (0 : ℝ) = m := hz
      linarith
    rw [thirdVariance]
    rw [h3] at h5
    positivity
  · intro N hN
    let f : ℝ → ℝ := fun s => max 0 (min s 1)
    have hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s = s := fun s hs => by
      simp only [f, min_eq_left hs.2, max_eq_right hs.1]
    have htest : VarianceTest μ f := by
      have hc : Continuous f := by fun_prop
      refine ⟨hc.measurable, ⟨1, fun q => ?_⟩, .of_forall fun q => hc.continuousWithinAt⟩
      exact abs_le.2 ⟨by linarith [le_max_left 0 (min q 1)], max_le zero_le_one (min_le_right _ _)⟩
    have h := variance_root C hβ hμ N hN f htest
    have h1 : thirdVariance μ f = thirdVariance μ fun s => s := by
      have h2 : ∀ q : Level, f q = q := fun q => hf q q.2
      simp only [thirdVariance, h2]
    have h3 : ∀ m, (pairMean β (N m) f) = pairMean β (N m) fun s => s := fun m => by
      funext x g
      simp only [pairMean]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      rw [hf _ ⟨abs_nonneg _, abs_le.2 (siteOverlap_mem (N m) x σ τ)⟩]
    simpa only [h1, h3] using h

/-- Proposition 5.1, the pair estimate: the pressure cost of a spatial variation of the overlap. The
constant `a` depends on `β` alone. For every number `m` of parts and every tolerance `ε` there is a
bound `b` such that, for all symmetric stochastic `S` and `T` with entries at most `b` and every
partition into `m` parts, the pairs are covered by at most `exp (ε n)` classes with profiles `r`. On
a class `z - r` vanishes in the mean on each part and is small under `S` and `T`, and the pressure
on every nonempty subset is at most `2 P - a ‖(I - S) r‖²_{2,n} + ε`, with the mean over the sites
in this norm. No sign is assumed for the matrix `S`: it may have negative eigenvalues. That `r`
consists of bin averages of `z`, as in the paper, is not stated here. Hypotheses: `1 < β`, `μ` is
the Parisi measure, and `Cited` (13 public results, one of them from an earlier paper of the same
author). -/
theorem pair_estimate (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ b : ℝ, 0 < b ∧
      ∀ N : Network, (∀ x y, N.S x y ≤ b) →
      ∀ T : Site N → Site N → ℝ, IsKernel T → (∀ x y, T x y ≤ b) → ∀ part : Site N → Fin m,
      ∃ (ι : Type) (_ : Fintype ι) (cls : ι → Finset (Fin 2 → Spin N)) (r : ι → Site N → ℝ),
        (Fintype.card ι : ℝ) ≤ Real.exp (ε * N.n) ∧ (∀ σ, ∃ i, σ ∈ cls i) ∧
        ∀ i, (∀ x, |r i x| ≤ 1) ∧
          (∀ σ ∈ cls i,
            (∀ j, ∑ x ∈ Finset.univ.filter (fun x => part x = j), (prodSpin N σ x - r i x) = 0) ∧
            sqNorm N (act N.S fun x => prodSpin N σ x - r i x) ≤ ε ∧
            sqNorm N (act T fun x => prodSpin N σ x - r i x) ≤ ε) ∧
          ∀ A ⊆ cls i, A.Nonempty →
            pressureOn β N A ≤
              2 * parisi β μ - a * sqNorm N (fun x => r i x - act N.S (r i) x) + ε :=
  pair_gap C hβ hμ

end
end SpinGlass
