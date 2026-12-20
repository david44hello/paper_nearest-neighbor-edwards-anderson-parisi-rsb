-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Paths
public import SpinGlass.Proofs.TorusSymmetry
import Mathlib.Tactic.Positivity

/-! Deterministic sites on tori of arbitrary side length at least three. -/
public section
noncomputable section
open Finset Filter Topology
namespace SpinGlass

variable {N : Network} {k s d L : ℕ}

private theorem torus_entry (β : ℝ) (h : Torus N d L) (x y : Site N) (D : ℕ)
    (hxy : ∃ t ≤ D, 0 < step N t x y) (a b : Fin k) :
    sample β N (fun σ => (localBlock N x σ a b - localBlock N y σ a b)^2) ≤
    walkFactor D * edgeError β N := by
  have hedge : EdgeTransitive N := fun _ _ _ _ hu hv => h.edge_transitive hu hv
  by_cases hab : a < b
  · simp only [localBlock,ite_eq_left hab]
    rw [sample_pair β N a b hab.ne (fun σ τ => (overlap N x σ τ - overlap N y σ τ)^2)]
    exact near_estimate β N hedge x y D hxy
  · simp only [localBlock,ite_eq_right hab,sample,sub_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero,sum_const_zero]
    exact mul_nonneg (walkFactor_nonneg _) (edge_error_nonneg _ _)

private theorem sample_sum (β : ℝ) (N : Network) {ι : Type} (t : Finset ι)
    (f : ι → Replicas N k → ℝ) :
    sample β N (fun σ => ∑ i ∈ t, f i σ) = ∑ i ∈ t, sample β N (f i) := by
  simp only [sample,mul_sum]
  rw [sum_comm]

private theorem torus_cost (β : ℝ) (h : Torus N d L) (x : Sites N s) (y : Site N) (D k : ℕ)
    (hxy : ∀ i, ∃ t ≤ D, 0 < step N t (x i) y) :
    sample β N (fun σ : Replicas N k =>
      blockCost (fun i => localBlock N (x i) σ) (fun _ => localBlock N y σ)) ≤
    (s:ℝ) * (k * (k * (walkFactor D * edgeError β N))) := by
  unfold blockCost
  simp_rw [sample_sum]
  have hall := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin s) _ =>
    Finset.sum_le_sum (s := Finset.univ) fun (a : Fin k) _ =>
      Finset.sum_le_sum (s := Finset.univ) fun (b : Fin k) _ => torus_entry β h (x i) y D (hxy i) a b
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hall

private theorem sample_difference (β : ℝ) (N : Network)
    (u v cost : Replicas N k → ℝ) (ε B : ℝ) (h : ∀ σ, |u σ - v σ| ≤ ε + B * cost σ) :
    |sample β N u - sample β N v| ≤ ε + B * sample β N cost := by
  unfold sample
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ σ, (repMass β N σ * ε + B * (repMass β N σ * cost σ)) := by
      apply sum_le_sum
      intro σ _
      rw [← mul_sub,abs_mul,abs_of_nonneg (rep_nonneg β σ)]
      exact (mul_le_mul_of_nonneg_left (h σ) (rep_nonneg β σ)).trans_eq (by ring)
    _ = _ := by rw [sum_add_distrib,← sum_mul,rep_sum,one_mul,← mul_sum]

private theorem center_site (N : Network) (D : ℕ) (x : Sites N s)
    (hx : Near N D x) : ∃ y : Site N, ∀ i, ∃ t ≤ D, 0 < step N t (x i) y := by
  by_cases hs : 0 < s
  · exact ⟨x ⟨0,hs⟩,fun i => hx i ⟨0,hs⟩⟩
  exact ⟨⟨0,N.positive⟩,fun i => (hs (Nat.zero_le i.val |>.trans_lt i.isLt)).elim⟩

theorem torus_estimate (β : ℝ) : TorusEstimate β := by
  intro N L h s D x hx k F hF ε hε
  obtain ⟨B,hB,hmod⟩ := test_modulus hF hε
  refine ⟨B * ((s:ℝ) * (k * (k * walkFactor D))), ?_⟩
  intro m
  obtain ⟨y,hy⟩ := center_site (N m) D (x m) (hx m)
  let u := fun σ : Replicas (N m) k => F (fun i => localBlock (N m) (x m i) σ)
  let v := fun σ : Replicas (N m) k => F (fun _ => localBlock (N m) y σ)
  let cost := fun σ : Replicas (N m) k => blockCost
    (fun i => localBlock (N m) (x m i) σ) (fun _ => localBlock (N m) y σ)
  have hdiff := sample_difference β (N m) u v cost ε B
    (fun σ => hmod _ (in_blockBox _ (x m) σ) _ (in_blockBox _ (fun _ => y) σ))
  have hc : sample β (N m) cost ≤ (s:ℝ) * (k * (k * (walkFactor D * edgeError β (N m)))) :=
    torus_cost β (h m) (x m) y D k hy
  have he : jointTest β (N m) (fixed (N m) (x m)) F = sample β (N m) u := by
    rw [sample_eq]
    simp [jointTest,fixed,ite_mul,u]
  have hr : rootTest β (N m) (diagonal F) = sample β (N m) v := by
    rw [fixed_root β _ (h m).vertex_transitive y,sample_eq]
    rfl
  rw [he,hr]
  linarith only [hdiff,mul_le_mul_of_nonneg_left hc hB]

theorem torus_translation (β : ℝ) : Translation β :=
  fun N _ _ h f _ x p => fixed_moment β N h.vertex_transitive f x p

theorem torus_variance_reduced (C : Cascade) (N : ℕ → Network)
    (L : ℕ → ℕ) (h : TorusFamily N L) (hc : Extraction C N) (hr : Reconstruction C)
    (x : ∀ m, Site (N m)) (f : ℝ → ℝ) (hf : admissible C f) :
    Tendsto (fun m => envVar C.β (N m) f (atSite (N m) (x m))) atTop
      (𝓝 ((second C f - mean C f ^ 2) / 3)) := by
  refine (variance_from_extraction hc hr hf).congr' (Eventually.of_forall fun m => ?_)
  dsimp only [envVar]
  rw [torus_translation C.β _ _ _ (h m) f hf.1 (x m) 2,
      torus_translation C.β _ _ _ (h m) f hf.1 (x m) 1]

end SpinGlass
