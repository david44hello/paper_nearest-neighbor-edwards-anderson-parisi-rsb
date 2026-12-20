-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Walk
public import SpinGlass.Proofs.Sync
import Mathlib.Tactic.Positivity

/-! Bounded continuous tests of the full joint overlap array. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Finset
namespace SpinGlass

variable {N : Network} {s k : ℕ}

def blockCost (u v : Fin s → Block k) :=
  ∑ i, ∑ a, ∑ d, (u i a d - v i a d)^2

theorem blockCost_nonneg (u v : Fin s → Block k) : 0 ≤ blockCost u v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem blockCost_entry (u v : Fin s → Block k) (i : Fin s) (a d : Fin k) :
    (u i a d - v i a d)^2 ≤ blockCost u v := by
  unfold blockCost
  refine le_trans ?_ (single_le_sum
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a))
  exact single_le_sum (f := fun j => (u i a j - v i a j)^2) (fun _ _ => sq_nonneg _) (mem_univ d)

def blockBox (s k : ℕ) : Set (Fin s → Block k) :=
  Set.Icc (fun _ _ _ => -1) (fun _ _ _ => 1)

theorem in_blockBox (N : Network) (x : Fin s → Site N) (σ : Replicas N k) :
    (fun i => localBlock N (x i) σ) ∈ blockBox s k := by
  have h (i : Fin s) (a d : Fin k) : |localBlock N (x i) σ a d| ≤ 1 := by
    unfold localBlock
    split
    · exact smooth_bound N _ (spin_product_abs N (σ a,σ d)) (x i)
    · simp
  exact ⟨fun i a d => (abs_le.mp (h i a d)).1, fun i a d => (abs_le.mp (h i a d)).2⟩

theorem test_modulus {F : (Fin s → Block k) → ℝ} (hf : Test F)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ blockBox s k, ∀ v ∈ blockBox s k,
      |F u - F v| ≤ ε + B * blockCost u v := by
  have hc : IsCompact (blockBox s k) := isCompact_Icc
  obtain ⟨hF,M,hM⟩ := hf
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨δ,hδ,hmod⟩ :=
    Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hF.continuousOn) ε he
  let B := 2*M/δ^2
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro u hu v hv
  by_cases h : blockCost u v < δ^2
  · have hdist : dist u v < δ := by
      apply (dist_pi_lt_iff hδ).mpr
      intro i
      apply (dist_pi_lt_iff hδ).mpr
      intro a
      apply (dist_pi_lt_iff hδ).mpr
      intro d
      rw [Real.dist_eq]
      have hs := (blockCost_entry u v i a d).trans_lt h
      exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hs hδ.le)
    have hsmall := hmod u hu v hv hdist
    rw [Real.dist_eq] at hsmall
    exact hsmall.le.trans (le_add_of_nonneg_right (mul_nonneg hB (blockCost_nonneg _ _)))
  · have hh := mul_le_mul_of_nonneg_left (le_of_not_gt h) hB
    have heq : B * δ^2 = 2*M := div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')
    linarith only [he,heq,hh,abs_sub (F u) (F v),hM u,hM v]

theorem total_cost (β : ℝ) (N : Network) (p : Site N → Selection N s) (D k : ℕ)
    (hp : ∀ (i : Fin s) x z, (∑ y, if y i = z then p x y else 0) ≤
      ∑ t ∈ Finset.range (D+1), step N t x z) :
    observe β N p (fun (σ : Replicas N k) x y =>
      blockCost (fun i => localBlock N (y i) σ) (fun _ => localBlock N x σ)) ≤
      (s:ℝ) * (k * (k * (walkFactor D * edgeError β N))) := by
  unfold blockCost
  simp_rw [obs_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin s) _ =>
    Finset.sum_le_sum (s := Finset.univ) fun (a : Fin k) _ =>
      Finset.sum_le_sum (s := Finset.univ) fun (d : Fin k) _ => obs_entry β N p D hp i a d
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

theorem walk_estimate (β : ℝ) (N : ℕ → Network) : WalkEstimate β N := by
  intro s D w hw k F hf ε he
  obtain ⟨B,hB,hmod⟩ := test_modulus hf he
  refine ⟨B * ((s:ℝ) * (k * (k * walkFactor D))), ?_⟩
  intro m
  obtain ⟨p,hp,hn,hwt,hd⟩ := hw m
  let u : Obs (N m) k s := fun σ _ y => F (fun i => localBlock (N m) (y i) σ)
  let v : Obs (N m) k s := fun σ x _ => F (fun _ => localBlock (N m) x σ)
  let cost : Obs (N m) k s := fun σ x y =>
    blockCost (fun i => localBlock (N m) (y i) σ) (fun _ => localBlock (N m) x σ)
  have hpt (σ x y) : |u σ x y - v σ x y| ≤ ε + B * cost σ x y :=
    hmod _ (in_blockBox _ y σ) _ (in_blockBox _ (fun _ => x) σ)
  have hhi : observe β (N m) p u - observe β (N m) p v ≤
      ε + B * observe β (N m) p cost := by
    rw [← obs_sub,← obs_affine β (N m) p hn]
    exact obs_mono hp fun σ x y => (abs_le.mp (hpt σ x y)).2
  have hlo : observe β (N m) p v - observe β (N m) p u ≤
      ε + B * observe β (N m) p cost := by
    rw [← obs_sub,← obs_affine β (N m) p hn]
    exact obs_mono hp fun σ x y => by linarith only [(abs_le.mp (hpt σ x y)).1]
  obtain ⟨h1,h2⟩ := obs_test β (N m) p hn (w m) hwt F
  rw [← h1,← h2]
  change |observe β (N m) p u - observe β (N m) p v| ≤ _
  have hc : observe β (N m) p cost ≤
      (s:ℝ) * (k * (k * (walkFactor D * edgeError β (N m)))) := total_cost β _ _ _ _ hd
  have hmul := mul_le_mul_of_nonneg_left hc hB
  exact abs_le.mpr ⟨by linarith only [hlo,hmul], by linarith only [hhi,hmul]⟩

theorem walks_from_cover {C : Cascade} {N : ℕ → Network}
    (hd : diffuse N) (h : Extraction C N) (hr : Reconstruction C)
    {P : ℝ} (hconc : Concentration C.β P N) (g : Gain) (hcoef : g.c = C.β^2/4)
    {T : ∀ m, Kernel (N m)} (hT : Aux N T)
    {b : ∀ m, Bins (N m)} (hb : ∃ M, ∀ m, few (N m) (b m) M)
    (hcvr : PairCover C.β P N T b (ShiftEstimate g))
    (s D : ℕ) (w : ∀ m, Selection (N m) s) (hw : ∀ m, Walks (N m) D (w m)) :
    JointLimit C.β N w (signed C) ∧ JointLaws C.β N w (signed C) :=
  walks_of_pressure hd h hr (walk_estimate _ _) hconc g hcoef hT hb hcvr s D w hw

end SpinGlass
