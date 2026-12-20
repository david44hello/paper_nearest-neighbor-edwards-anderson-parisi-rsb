-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Relabel
import Mathlib.Tactic.Positivity

/-! Transfer of edge control to deterministic sites in transitive networks. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
namespace SpinGlass

def Transitive (N : Network) :=
  ∀ x y : Site N, ∃ e : Equiv.Perm (Site N), e x = y ∧ ∀ u v, N.S (e u) (e v) = N.S u v

def EdgeTransitive (N : Network) :=
  ∀ x y z w : Site N, 0 < N.S x y → 0 < N.S z w →
    ∃ e : Equiv.Perm (Site N), e x = z ∧ e y = w ∧ ∀ u v, N.S (e u) (e v) = N.S u v

def increment (β : ℝ) (N : Network) (x y : Site N) :=
  ∑ σ : PairSpin N, annealed β N σ *
    (overlap N x σ.1 σ.2 - overlap N y σ.1 σ.2)^2

theorem increment_eq (β : ℝ) (N : Network) (x y : Site N) :
    increment β N x y = ∫ g, ∑ σ : Spin N, ∑ τ : Spin N,
      gibbs β N g σ * gibbs β N g τ * (overlap N x σ τ - overlap N y σ τ)^2 ∂noiseLaw N :=
  (annealed_test β N (fun σ τ => (overlap N x σ τ - overlap N y σ τ)^2)).symm

theorem increment_invariant (β : ℝ) (N : Network) (e : Equiv.Perm (Site N))
    (he : ∀ x y, N.S (e x) (e y) = N.S x y) (x y : Site N) :
    increment β N x y = increment β N (e x) (e y) := by
  rw [increment_eq,increment_eq,← noise_invariant e]
  apply integral_congr_ae
  filter_upwards with g
  rw [← Equiv.sum_comp (relabel e)]
  apply sum_congr rfl
  intro σ _
  rw [← Equiv.sum_comp (relabel e)]
  simp only [gibbs_invariant e he,overlap_invariant e he]

theorem edge_homogeneous (β : ℝ) (N : Network) (h : EdgeTransitive N)
    (x y : Site N) (hxy : 0 < N.S x y) : increment β N x y = edgeError β N := by
  have hrow (z w : Site N) :
      N.S z w * increment β N z w = N.S z w * increment β N x y := by
    rcases (N.nonneg z w).eq_or_lt with he | hp
    · simp [← he]
    obtain ⟨e, hz, hw, hpres⟩ := h z w x y hp hxy
    rw [increment_invariant β N e hpres z w,hz,hw]
  change _ = avg N (fun z => ∑ w, N.S z w * _)
  have hin (z w : Site N) := increment_eq β N z w
  simp_rw [← hin,hrow,← sum_mul,N.row,one_mul,avg_const]

theorem edge_error_nonneg (β : ℝ) (N : Network) : 0 ≤ edgeError β N := by
  rw [error_eq]
  exact sum_nonneg fun σ _ => mul_nonneg (annealed_nonneg _ _ _) (edge_nonneg _ _)

theorem inc_triangle (β : ℝ) (N : Network) (x y z : Site N) :
    increment β N x z ≤ 2 * increment β N x y + 2 * increment β N y z := by
  unfold increment
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro σ _
  rw [mul_left_comm (2:ℝ), mul_left_comm (2:ℝ) (annealed β N σ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (annealed_nonneg _ _ _)
  nlinarith only [sq_nonneg (overlap N x σ.1 σ.2 + overlap N z σ.1 σ.2 -
    2 * overlap N y σ.1 σ.2)]

theorem path_estimate (β : ℝ) (N : Network) (h : EdgeTransitive N)
    (x y : Site N) (t : ℕ) (ht : 0 < step N t x y) :
    increment β N x y ≤ jumpFactor t * edgeError β N := by
  induction t generalizing y with
  | zero =>
    by_cases hxy : x = y
    · subst y
      simp [increment,jumpFactor]
    simp [step,hxy] at ht
  | succ t ih =>
    have hstep : ∃ z, 0 < step N t x z * N.S z y := by
      by_contra! hall
      rw [step] at ht
      exact ht.not_ge (sum_nonpos fun z _ => hall z)
    obtain ⟨z,hz⟩ := hstep
    have hp := pos_of_mul_pos_left hz (N.nonneg z y)
    have hs := pos_of_mul_pos_right hz (step_nonneg N t x z)
    have he := inc_triangle β N x z y
    rw [edge_homogeneous β N h z y hs] at he
    rw [jumpFactor]
    linarith only [ih z hp,he]

theorem near_estimate (β : ℝ) (N : Network) (h : EdgeTransitive N)
    (x y : Site N) (D : ℕ) (hh : ∃ t ≤ D, 0 < step N t x y) :
    increment β N x y ≤ walkFactor D * edgeError β N := by
  obtain ⟨t,ht,hxy⟩ := hh
  have hnn (i : ℕ) : 0 ≤ jumpFactor i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [jumpFactor]; positivity
  have hle : jumpFactor t ≤ walkFactor D :=
    single_le_sum (fun i _ => hnn i) (mem_range.mpr (Nat.lt_succ_of_le ht))
  exact (path_estimate β N h x y t hxy).trans
    (mul_le_mul_of_nonneg_right hle (edge_error_nonneg _ _))

theorem fixed_root (β : ℝ) (N : Network) (h : Transitive N)
    (x : Site N) {k : ℕ} (F : Block k → ℝ) :
    rootTest β N F = oneTest β N x F := by
  have hxy (y : Site N) : oneTest β N y F = oneTest β N x F := by
    obtain ⟨e,he,hpres⟩ := h y x
    rw [one_invariant e hpres,he]
  unfold rootTest
  simp_rw [hxy]
  exact avg_const N _

theorem fixed_moment (β : ℝ) (N : Network) (h : Transitive N)
    (f : ℝ → ℝ) (x : Site N) (p : ℕ) :
    samplingMoment β N f (atSite N x) p = samplingMoment β N f (uniform N) p := by
  let M := fun y => ∫ g, condMean β N f y g ^ p ∂noiseLaw N
  have hxy (y : Site N) : M y = M x := by
    obtain ⟨e,he,hpres⟩ := h y x
    unfold M
    rw [← noise_invariant e]
    simp_rw [cond_invariant e hpres,he]
  change ∑ y, atSite N x y * M y = ∑ y, uniform N y * M y
  have hn := Nat.cast_ne_zero (R := ℝ) |>.mpr N.positive.ne'
  simp_rw [hxy]
  simp [atSite, uniform, ite_mul, Site, hn]

end SpinGlass
