-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomBlock
public import SpinGlass.Proofs.MomNorm
public import SpinGlass.Proofs.MomLink

/-! Exceptional bins in the independent systems. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

/-- `∏_{a ∈ A} σ_x^a`. -/
def monomial {I : Type} (A : Finset I) (s : I → Bool) : ℝ := ∏ a ∈ A, signVal (s a)

/-- The sites in bins on which the bin averages of all pair products are close to `D`, but
the bin average of the monomial is not close to `d`. -/
def badSites (N : Network) {I : Type} {M : ℕ} (part : Site N → Fin M) (D : I → I → ℝ) (d η ε : ℝ)
    (A : Finset I) (σ : I → Spin N) : Set (Site N) :=
  {x | (∀ a b, a ≠ b → |act (binKernel part) (spinProd N (σ a) (σ b)) x - D a b| < η) ∧
    ε < |act (binKernel part) (fun y => monomial A fun a => σ a y) x - d|}

/-- Bin averages in the coordinates of the blocks. -/
theorem act_blocks {N : Network} {T : Site N → Site N → ℝ} {K : Type} [Fintype K]
    [DecidableEq K] {l : K → ℕ} (φ : (Σ j, Fin (l j)) ≃ Site N)
    (hφ : ∀ p q, T (φ p) (φ q) = if p.1 = q.1 then 1 / (l p.1 : ℝ) else 0) (v : Site N → ℝ)
    (j : K) (i : Fin (l j)) : act T v (φ ⟨j, i⟩) = (∑ i', v (φ ⟨j, i'⟩)) / l j := by
  unfold act
  rw [← Equiv.sum_comp φ, Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp only [hφ, ite_true]
    rw [← Finset.mul_sum]; ring
  · intro j' _ hj
    simp [hφ, hj.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- The rate `γ` does not depend on the number of bins. -/
theorem exceptional_bound (C : Cited) {β : ℝ} (hβ : 0 < β) {μ : ProbabilityMeasure Level}
    (hμ : IsParisiMeasure β μ) {I : Type} [Fintype I] [DecidableEq I] (γ : I → Bool) {k : ℕ}
    (hγ : Groups γ k) {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧
      ∀ M : ℕ, ∃ L n₀ : ℕ, ∀ N : Network, n₀ ≤ N.n → ∀ part : Site N → Fin M,
        (∀ x, L ≤ binCard part x) → ∀ A : Finset I, A.Nonempty → ∀ r s : ℝ, |r| ≤ s → s ≤ 1 →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : I → ℝ≥0 → Ω → ℝ) (X : I → ℝ → Ω → ℝ),
          ScalarPaths P β μ (groupMatrix γ |r| s) W X →
          annProb β (binNet N part) {σ | ρ ≤ avg N ((badSites N part (groupMatrix γ r s)
            (signMoment P X γ r A) η ε A σ).indicator fun _ => 1)} ≤ Real.exp (-c * N.n) := by
  classical
  obtain ⟨η, C₀, c₀, N₀, hη, hC₀, hc₀, hss⟩ := C.sourceSuppression β hβ μ hμ I γ k hγ ε hε
  refine ⟨η, hη, fun ρ hρ => ⟨c₀ * ρ / 2, by positivity, fun M => ?_⟩⟩
  have hlog0 : 0 ≤ Real.log (1 + C₀) := Real.log_nonneg (by linarith)
  refine ⟨N₀, ⌈M * Real.log (1 + C₀) / (c₀ * ρ / 2)⌉₊,
    fun N hn₀ part hpart A hA r s hrs hs Ω _ P _ W X hX => ?_⟩
  have hn := N_pos N
  obtain ⟨K, _, _, l, φ, hKM, hl, hcard, hker⟩ := exists_blocks part
  set D := groupMatrix γ r s
  set d := signMoment P X γ r A
  -- the exceptional event in one mean-field system
  let B : ∀ j, Set (I → Fin (l j) → Bool) := fun j =>
    {τ | (∀ a b, a ≠ b → ∀ x, |siteOverlap (meanField (l j) (hl j)) x (τ a) (τ b) - D a b| < η) ∧
      ε < |avg (meanField (l j) (hl j)) (fun x => ∏ a ∈ A, signVal (τ a x)) - d|}
  have hB : ∀ j, annProb (I := I) β (meanField (l j) (hl j)) (B j) ≤ C₀ * Real.exp (-c₀ * l j) := by
    intro j
    have hN₀ : N₀ ≤ l j := by rw [← hcard j ⟨0, hl j⟩]; exact hpart _
    have h := hss (l j) (hl j) hN₀ η hη le_rfl A hA r s hrs hs Ω P W X hX
    simp only [pi_gibbs_real] at h
    exact h
  -- a bad site lies in an exceptional block
  let res : (I → Spin N) → ∀ j, I → Fin (l j) → Bool := fun σ j a i => σ a (φ ⟨j, i⟩)
  have hbad : ∀ σ : I → Spin N, ∀ j i, φ ⟨j, i⟩ ∈ badSites N part D d η ε A σ → res σ j ∈ B j := by
    intro σ j i ⟨h1, h2⟩
    constructor
    · intro a b hab x
      have h3 := h1 a b hab
      rw [act_blocks φ hker] at h3
      have h4 : siteOverlap (meanField (l j) (hl j)) x (res σ j a) (res σ j b) =
          (∑ i', spinProd N (σ a) (σ b) (φ ⟨j, i'⟩)) / l j := by
        change ∑ i' : Fin (l j), 1 / (l j : ℝ) *
          (signVal (σ a (φ ⟨j, i'⟩)) * signVal (σ b (φ ⟨j, i'⟩))) = _
        rw [← Finset.mul_sum, one_div, div_eq_inv_mul]; rfl
      rw [h4]; exact h3
    · rw [act_blocks φ hker] at h2
      exact h2
  let J : (I → Spin N) → Finset K := fun σ => Finset.univ.filter fun j => res σ j ∈ B j
  have hcount : ∀ σ : I → Spin N,
      ρ ≤ avg N ((badSites N part D d η ε A σ).indicator fun _ => 1) →
        ρ * N.n ≤ ∑ j ∈ J σ, (l j : ℝ) := by
    intro σ h
    unfold avg at h
    rw [le_div_iff₀ hn] at h
    refine h.trans ?_
    rw [← Equiv.sum_comp φ, Fintype.sum_sigma]
    simp only [J]
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : res σ j ∈ B j
    · rw [ite_eq_left hj]
      calc _ ≤ ∑ _i : Fin (l j), (1 : ℝ) := Finset.sum_le_sum fun i _ =>
            Set.indicator_le_self' (fun _ _ => zero_le_one) _
        _ = l j := by simp
    · rw [ite_eq_right hj]
      refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
      exact Set.indicator_of_notMem (fun h' => hj (hbad σ j i h')) _
  -- union over the possible collections of exceptional blocks
  let G : Finset (Finset K) := Finset.univ.filter fun S => ρ * N.n ≤ ∑ j ∈ S, (l j : ℝ)
  let ev : Finset K → Set (I → Spin (binNet N part)) := fun S => {σ | ∀ j ∈ S, res σ j ∈ B j}
  have hS : ∀ S ∈ G, annProb β (binNet N part) (ev S) ≤
      C₀ ^ S.card * Real.exp (-c₀ * (ρ * N.n)) := by
    intro S hS
    have h1 : annProb β (binNet N part) (ev S) =
        ∏ j ∈ S, annProb (I := I) β (meanField (l j) (hl j)) (B j) :=
      block_prob β N l hl φ (binKernel_isKernel part) hker S B
    rw [h1]
    calc _ ≤ ∏ j ∈ S, C₀ * Real.exp (-c₀ * l j) :=
          Finset.prod_le_prod₀ (fun j _ => annProb_nonneg _) fun j _ => hB j
      _ = C₀ ^ S.card * Real.exp (-c₀ * ∑ j ∈ S, (l j : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, Finset.mul_sum]
      _ ≤ _ := by
          have h2 := (Finset.mem_filter.mp hS).2
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith
  calc _ ≤ annMean β (binNet N part) fun σ => ∑ S ∈ G, (ev S).indicator (fun _ => 1) σ := by
        refine annMean_mono fun σ => ?_
        by_cases hσ : ρ ≤ avg N ((badSites N part D d η ε A σ).indicator fun _ => 1)
        · rw [Set.indicator_of_mem (by exact hσ)]
          have h1 : J σ ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcount σ hσ⟩
          have h2 : σ ∈ ev (J σ) := fun j hj => (Finset.mem_filter.mp hj).2
          calc (1 : ℝ) = (ev (J σ)).indicator (fun _ => (1 : ℝ)) σ := by rw [Set.indicator_of_mem h2]
            _ ≤ _ := Finset.single_le_sum (f := fun S => (ev S).indicator (fun _ => (1 : ℝ)) σ)
                (fun S _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) h1
        · rw [Set.indicator_of_notMem (by exact hσ)]
          exact Finset.sum_nonneg fun S _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    _ = ∑ S ∈ G, annProb β (binNet N part) (ev S) := annMean_sum _ _
    _ ≤ ∑ S ∈ G, C₀ ^ S.card * Real.exp (-c₀ * (ρ * N.n)) := Finset.sum_le_sum hS
    _ ≤ ∑ S : Finset K, C₀ ^ S.card * Real.exp (-c₀ * (ρ * N.n)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ => by positivity
    _ = (1 + C₀) ^ Fintype.card K * Real.exp (-c₀ * (ρ * N.n)) := by
        rw [← Finset.sum_mul]
        congr 1
        have h := Fintype.sum_pow_mul_eq_add_pow K C₀ 1
        simp only [one_pow, mul_one] at h
        rw [h, add_comm]
    _ ≤ Real.exp (M * Real.log (1 + C₀)) * Real.exp (-c₀ * (ρ * N.n)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
        exact pow_le_pow_right₀ (by linarith) hKM
    _ ≤ _ := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : M * Real.log (1 + C₀) / (c₀ * ρ / 2) ≤ N.n :=
          (Nat.le_ceil _).trans (by exact_mod_cast hn₀)
        rw [div_le_iff₀ (by positivity)] at h1
        linarith

end SpinGlass
