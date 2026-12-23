-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainPolarTower

/-! The energy, the correction, the cross term and the trace term as sums over
pairs of increments with the kernel weights, and the two inequalities. -/
@[expose] public section
noncomputable section
open Finset
namespace SpinGlass.PolarTower
variable {R ι : Type} [CommRing R] [Algebra ℝ R] [Fintype ι] (A : PolarTower R ι)

def cutP (i : ℕ) (v : ι → R) (α : ι) : R := if A.lev α ≤ i then A.P i (v α) else 0

def energy (v : ι → R) : ℝ := ∑ i ∈ range A.L, A.c i *
  A.E (∑ α, ∑ β, A.B i α β * (v α - A.cutP i v α) * (v β - A.cutP i v β))

def cov (i : ℕ) (v : ι → R) (α β : ι) : R :=
  if A.Cut i α β then A.P i (v α * A.p β) - A.P i (v α) * A.P i (A.p β) else 0

def covSum (v : ι → R) (α β : ι) : R := ∑ i ∈ range A.L, A.c i • A.cov i v α β

def corr (v : ι → R) : ℝ :=
  ∑ i ∈ range A.L, A.c i * A.E (∑ α, ∑ β, A.cov i v α β * A.cov i v β α) -
  A.E (∑ α, ∑ β, A.covSum v α β * (A.covSum v β α -
    ∑ i ∈ range A.L, A.del i • if A.Cut i α β then A.P i (A.covSum v β α) else 0))

def cross (M : ι → ι → ℝ) (v : ι → R) : ℝ := ∑ i ∈ range A.L, A.c i *
  A.E (∑ α, ∑ β, ∑ β', M β β' • (A.cov i v α β * A.B i β' α))

def trSq (M : ι → ι → ℝ) (N : ι → ι → R) : R :=
  ∑ α, ∑ β, ∑ α', ∑ β', (M α β * M α' β') • (N β α' * N β' α)

def trace (M : ι → ι → ℝ) : ℝ :=
  A.E (trSq M fun α β => ∑ l ∈ range A.L, A.c l • A.B l α β) +
    ∑ i ∈ range A.L, A.c i * A.E (trSq M (A.B i))

/-- The increment of a vector field. -/
def dv (v : ι → R) (j : ℕ) (α : ι) : R := A.dif j (v α)
/-- A constant matrix times a vector field. -/
def mv (M : ι → ι → ℝ) (w : ι → R) (α : ι) : R := ∑ β, M α β • w β

lemma P_centered (i : ℕ) (x y : R) :
    A.P i ((x - A.P i x) * (y - A.P i y)) = A.P i (x * y) - A.P i x * A.P i y := by
  have h : (x - A.P i x) * (y - A.P i y) =
      x * y - A.P i x * y - A.P i y * x + A.P i x * A.P i y := by ring
  rw [h, map_add, map_sub, map_sub, A.pull, A.pull, A.pull, A.P_P_le le_rfl]
  ring

theorem energy_eq (v : ι → R) : A.energy v =
    A.ws fun i j k => A.pr i (A.dv v j) (A.dv A.p k) (A.dv v j) (A.dv A.p k) := by
  have h1 : ∀ i ∈ range A.L, ∀ α β,
      A.E (A.B i α β * (v α - A.cutP i v α) * (v β - A.cutP i v β)) =
      ∑ j ∈ Ico i A.L, A.E (A.B i α β * (A.dif j (v α) * A.dif j (v β))) := by
    intro i hi α β
    have hi' := mem_range.mp hi
    by_cases h : A.Cut i α β
    · have hB := A.B_fix i hi' α β
      rw [cutP, cutP, ite_eq_left h.1, ite_eq_left h.2, mul_assoc, ← A.E_fix_mul hB, A.P_centered,
        A.cov_sum hi'.le, mul_sum, map_sum]
      exact sum_congr rfl fun j _ => A.E_fix_mul hB _
    · simp [A.B_cut i hi' α β h]
  have h2 : A.energy v = ∑ α, ∑ β, ∑ i ∈ range A.L, A.c i *
      ∑ j ∈ Ico i A.L, A.E (A.B i α β * (A.dif j (v α) * A.dif j (v β))) := by
    unfold energy
    simp only [map_sum, mul_sum (s := univ)]
    rw [sum_comm]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun β _ => sum_congr rfl fun i hi => by rw [h1 i hi]
  rw [h2]
  simp only [A.pair_B, pr, PolarMasses.ws_sum]
  rfl

lemma cut_iff (i : ℕ) (α β : ι) : A.Cut i α β ↔ max (A.lev α) (A.lev β) ≤ i := max_le_iff.symm

lemma cov_eq {i : ℕ} (hi : i < A.L) (v : ι → R) (α β : ι) : A.cov i v α β =
    A.tail (max (A.lev α) (A.lev β)) (fun j => A.dif j (v α) * A.dif j (A.p β)) i := by
  unfold cov tail
  rw [A.cov_sum hi.le]
  exact if_congr (A.cut_iff i α β) rfl rfl

theorem corr_eq (v : ι → R) : A.corr v =
    A.ws fun i j k => A.pr i (A.dv v j) (A.dv A.p k) (A.dv A.p j) (A.dv v k) := by
  have hS : ∀ α β, A.covSum v α β = ∑ i ∈ range A.L, A.c i •
      A.tail (max (A.lev α) (A.lev β)) (fun j => A.dif j (v α) * A.dif j (A.p β)) i :=
    fun α β => sum_congr rfl fun i hi => by rw [A.cov_eq (mem_range.mp hi)]
  have h1 : A.corr v = ∑ α, ∑ β,
      (∑ i ∈ range A.L, A.c i * A.E (A.cov i v α β * A.cov i v β α) -
        A.E (A.covSum v α β * (A.covSum v β α -
          ∑ i ∈ range A.L, A.del i • if A.Cut i α β then A.P i (A.covSum v β α) else 0))) := by
    unfold corr
    simp only [map_sum, sum_sub_distrib, mul_sum (s := univ)]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun α _ => sum_comm
  rw [h1]
  simp only [pr, PolarMasses.ws_sum]
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  have h2 := A.pair_T (max (A.lev α) (A.lev β)) (fun j => A.dif j (v α) * A.dif j (A.p β))
    (fun j => A.dif j (v β) * A.dif j (A.p α))
  have h3 : ∀ i ∈ range A.L, A.c i * A.E (A.cov i v α β * A.cov i v β α) = A.c i *
      A.E (A.tail (max (A.lev α) (A.lev β)) (fun j => A.dif j (v α) * A.dif j (A.p β)) i *
        A.tail (max (A.lev α) (A.lev β)) (fun j => A.dif j (v β) * A.dif j (A.p α)) i) := by
    intro i hi
    rw [A.cov_eq (mem_range.mp hi), A.cov_eq (mem_range.mp hi), max_comm (A.lev β)]
  rw [sum_congr rfl h3, hS α β, hS β α, max_comm (A.lev β)]
  simp only [A.cut_iff]
  rw [h2]
  refine PolarMasses.ws_congr fun i _ j _ k _ => ?_
  simp only [dv, mul_comm (A.dif k (v β))]

section Matrix
variable {M : ι → ι → ℝ}

lemma pr_right (i : ℕ) (u w u' w' : ι → R) : A.pr i u w u' (mv M w') =
    ∑ α, ∑ β, ∑ β', M β β' *
      if A.Cut i α β then A.E (A.P i (u α * u' β) * A.P i (w α * w' β')) else 0 := by
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  split_ifs
  · simp only [mv, mul_sum, map_sum]
    refine sum_congr rfl fun β' _ => ?_
    rw [mul_smul_comm, map_smul, mul_smul_comm, map_smul, smul_eq_mul]
  · simp

variable (hM : ∀ α β, M α β = M β α) (hb : ∀ α β, A.lev α ≠ A.lev β → M α β = 0)
include hb

lemma block_cut {β β' : ι} (h : M β β' ≠ 0) : A.lev β = A.lev β' := by
  by_contra h'
  exact h (hb β β' h')

include hM in
lemma pr_move (i : ℕ) (u w w₁ w₂ : ι → R) :
    A.pr i u w (mv M w₁) w₂ = A.pr i u w w₁ (mv M w₂) := by
  rw [pr_flip, pr_right, pr_right]
  refine sum_congr rfl fun α _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun β _ => sum_congr rfl fun β' _ => ?_
  rw [hM β' β]
  by_cases h : M β β' = 0
  · simp [h]
  · have h' := A.block_cut hb h
    have hc : A.Cut i α β' ↔ A.Cut i α β := by unfold Cut; rw [h']
    rw [if_congr hc rfl rfl, mul_comm (A.P i (w α * w₂ β'))]

theorem cross_eq (v : ι → R) : A.cross M v =
    A.ws fun i j k => A.pr i (A.dv v j) (A.dv A.p k) (A.dv A.p j) (mv M (A.dv A.p k)) := by
  have h1 : ∀ i ∈ range A.L, ∀ α β β', M β β' * A.E (A.cov i v α β * A.B i β' α) = M β β' *
      ∑ j ∈ Ico i A.L, A.E (A.B i β' α * (A.dif j (v α) * A.dif j (A.p β))) := by
    intro i hi α β β'
    have hi' := mem_range.mp hi
    by_cases hz : M β β' = 0
    · simp [hz]
    have hl := A.block_cut hb hz
    congr 1
    by_cases h : A.Cut i β' α
    · have hc : A.Cut i α β := ⟨h.2, hl ▸ h.1⟩
      have hB := A.B_fix i hi' β' α
      rw [cov, ite_eq_left hc, A.cov_sum hi'.le, mul_comm, mul_sum, map_sum]
      exact sum_congr rfl fun j _ => A.E_fix_mul hB _
    · simp [A.B_cut i hi' β' α h]
  have h2 : A.cross M v = ∑ α, ∑ β, ∑ β', M β β' * ∑ i ∈ range A.L, A.c i *
      ∑ j ∈ Ico i A.L, A.E (A.B i β' α * (A.dif j (v α) * A.dif j (A.p β))) := by
    unfold cross
    simp only [map_sum, map_smul, smul_eq_mul, mul_sum (s := univ)]
    rw [sum_comm]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun β _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun β' _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [h1 i hi]; ring
  rw [h2]
  simp only [A.pair_B, pr_right, PolarMasses.ws_sum, PolarMasses.ws_mul]
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => sum_congr rfl fun β' _ => ?_
  by_cases hz : M β β' = 0
  · simp [hz]
  have hl := A.block_cut hb hz
  congr 1
  refine PolarMasses.ws_congr fun i _ j _ k _ => ?_
  have hc : A.Cut i β' α ↔ A.Cut i α β := by unfold Cut; rw [hl]; exact and_comm
  rw [if_congr hc rfl rfl]
  simp only [dv, C, mul_comm (A.dif k (A.p α))]

include hM in
theorem trace_eq : A.trace M =
    A.ws fun i j k => A.pr i (A.dv A.p j) (mv M (A.dv A.p k)) (A.dv A.p j) (mv M (A.dv A.p k)) := by
  have h1 : ∀ α β α' β', (M α β * M α' β') *
      (A.E ((∑ l ∈ range A.L, A.c l • A.B l β α') * (∑ l ∈ range A.L, A.c l • A.B l β' α)) +
        ∑ i ∈ range A.L, A.c i * A.E (A.B i β α' * A.B i β' α)) =
      (M α β * M α' β') * ∑ i ∈ range A.L, A.c i *
        ∑ j ∈ Ico i A.L, A.E (A.B i β α' * A.C j β' α) := by
    intro α β α' β'
    by_cases hz : M α β = 0
    · simp [hz]
    by_cases hz' : M α' β' = 0
    · simp [hz']
    have hl := A.block_cut hb hz
    have hl' := A.block_cut hb hz'
    congr 1
    set H := ∑ l ∈ range A.L, A.c l • A.B l β' α with hH
    rw [sum_mul, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [smul_mul_assoc, map_smul, smul_eq_mul, ← mul_add]
    congr 1
    by_cases h : A.Cut i β α'
    · have hc : A.Cut i β' α := ⟨hl' ▸ h.2, hl ▸ h.1⟩
      have hB := A.B_fix i hi' β α'
      rw [← A.E_fix_mul hB H, ← map_add, ← mul_add, add_comm, ← A.score_sum hi' hc, mul_sum, map_sum]
      exact sum_congr rfl fun j _ => A.E_fix_mul hB _
    · simp [A.B_cut i hi' β α' h]
  have h2 : A.trace M = ∑ α, ∑ β, ∑ α', ∑ β', (M α β * M α' β') * ∑ i ∈ range A.L, A.c i *
        ∑ j ∈ Ico i A.L, A.E (A.B i β α' * A.C j β' α) := by
    simp only [← h1]
    unfold trace trSq
    simp only [map_sum (g := A.E) (s := univ), map_smul, smul_eq_mul, mul_sum (s := univ), mul_add,
      sum_add_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun β _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun α' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun β' _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h2]
  simp only [A.pair_B, ← PolarMasses.ws_mul, ← PolarMasses.ws_sum]
  refine PolarMasses.ws_congr fun i _ j _ k _ => ?_
  rw [pr_right]
  refine sum_congr rfl fun α _ => ?_
  have h3 : ∀ β' α', M β' α' * (if A.Cut i α β' then A.E (A.P i (A.dv A.p j α * A.dv A.p j β') *
      A.P i (mv M (A.dv A.p k) α * A.dv A.p k α')) else 0) = ∑ β, (M α β * M α' β') *
      if A.Cut i β α' then A.E (A.P i (A.C j β' α) * A.P i (A.C k β α')) else 0 := by
    intro β' α'
    rw [hM α' β']
    by_cases hz : M β' α' = 0
    · simp [hz]
    have hl' := A.block_cut hb hz
    have h4 : ∀ β, (M α β * M β' α') * (if A.Cut i β α' then
        A.E (A.P i (A.C j β' α) * A.P i (A.C k β α')) else 0) =
        (M α β * M β' α') * (if A.Cut i α β' then
        A.E (A.P i (A.C j β' α) * A.P i (A.C k β α')) else 0) := by
      intro β
      by_cases hz2 : M α β = 0
      · simp [hz2]
      have hl := A.block_cut hb hz2
      have hc : A.Cut i β α' ↔ A.Cut i α β' := by unfold Cut; rw [hl, hl']
      rw [if_congr hc rfl rfl]
    simp only [h4]
    by_cases hc : A.Cut i α β'
    · simp only [ite_eq_left hc, mv, sum_mul, map_sum, mul_sum]
      refine sum_congr rfl fun β _ => ?_
      rw [smul_mul_assoc, map_smul, mul_smul_comm, map_smul, smul_eq_mul]
      simp only [dv, C, mul_comm (A.dif j (A.p β'))]
      ring
    · simp [hc]
  simp only [h3]
  exact sum_comm.trans ((sum_congr rfl fun α' _ => sum_comm).trans sum_comm)

end Matrix

/-- `(e + r)` is nonnegative along `v + 2 t M p`, polarized. -/
theorem polarized {M : ι → ι → ℝ} (hM : ∀ α β, M α β = M β α)
    (hb : ∀ α β, A.lev α ≠ A.lev β → M α β = 0) (v : ι → R) (t : ℝ) :
    0 ≤ A.energy v + A.corr v + 4 * t * A.cross M v + 2 * t ^ 2 * A.trace M := by
  have h := PolarMasses.ws_nonneg (A := A.toPolarMasses)
    (f := fun i j k => A.pr i (A.dv v j) (A.dv A.p k) (A.dv v j) (A.dv A.p k) +
      A.pr i (A.dv v k) (A.dv A.p j) (A.dv v k) (A.dv A.p j) +
      2 * A.pr i (A.dv v j) (A.dv A.p k) (A.dv A.p j) (A.dv v k) +
      (4 * t) * (A.pr i (A.dv v j) (A.dv A.p k) (A.dv A.p j) (mv M (A.dv A.p k)) +
        A.pr i (A.dv v k) (A.dv A.p j) (A.dv A.p k) (mv M (A.dv A.p j))) +
      (4 * t ^ 2) * A.pr i (A.dv A.p j) (mv M (A.dv A.p k)) (A.dv A.p j) (mv M (A.dv A.p k)))
    (by
      intro i hi j _ k _
      have h0 := A.pr_square hi (A.dv v j) (A.dv A.p k) (A.dv A.p j)
        (fun α => A.dv v k α + (2 * t) • mv M (A.dv A.p k) α)
      rw [A.pr_add, A.pr_add, A.pr_symm i (A.dv A.p j) (fun α => _) (A.dv A.p j) (A.dv v k),
        A.pr_symm i (A.dv A.p j) (fun α => _) (A.dv A.p j) (mv M (A.dv A.p k)), A.pr_add, A.pr_add,
        A.pr_symm i (A.dv A.p j) (mv M (A.dv A.p k)) (A.dv A.p j) (A.dv v k),
        A.pr_flip i (A.dv A.p j) (A.dv v k) (A.dv A.p j) (A.dv v k),
        A.pr_flip i (A.dv A.p j) (A.dv v k) (A.dv A.p j) (mv M (A.dv A.p k)),
        A.pr_move hM hb] at h0
      linarith)
  rw [PolarMasses.ws_add, PolarMasses.ws_add, PolarMasses.ws_add, PolarMasses.ws_add, PolarMasses.ws_mul, PolarMasses.ws_mul,
    PolarMasses.ws_mul, PolarMasses.ws_add,
    PolarMasses.ws_swap fun i j k => A.pr i (A.dv v j) (A.dv A.p k) (A.dv v j) (A.dv A.p k),
    PolarMasses.ws_swap fun i j k => A.pr i (A.dv v j) (A.dv A.p k) (A.dv A.p j) (mv M (A.dv A.p k)),
    ← A.energy_eq, ← A.corr_eq, ← A.cross_eq hb, ← A.trace_eq hM hb] at h
  linarith

theorem corr_le (v : ι → R) : A.corr v ≤ A.energy v := by
  have h := PolarMasses.ws_nonneg (A := A.toPolarMasses)
    (f := fun i j k => A.pr i (A.dv v j) (A.dv A.p k) (A.dv v j) (A.dv A.p k) +
      A.pr i (A.dv v k) (A.dv A.p j) (A.dv v k) (A.dv A.p j) +
      (-2) * A.pr i (A.dv v j) (A.dv A.p k) (A.dv A.p j) (A.dv v k))
    (by
      intro i hi j _ k _
      have h0 := A.pr_square hi (A.dv v j) (A.dv A.p k) (A.dv A.p j)
        (fun α => 0 + (-1 : ℝ) • A.dv v k α)
      have hz : ∀ u w u' : ι → R, A.pr i u w u' (fun _ => 0) = 0 := by
        intro u w u'
        simp [pr]
      rw [A.pr_add, A.pr_add, hz, hz, A.pr_symm i (A.dv A.p j) (fun α => _) (A.dv A.p j) (A.dv v k),
        A.pr_add, hz, A.pr_flip i (A.dv A.p j) (A.dv v k) (A.dv A.p j) (A.dv v k)] at h0
      linarith)
  rw [PolarMasses.ws_add, PolarMasses.ws_add, PolarMasses.ws_mul,
    PolarMasses.ws_swap fun i j k => A.pr i (A.dv v j) (A.dv A.p k) (A.dv v j) (A.dv A.p k),
    ← A.energy_eq, ← A.corr_eq] at h
  linarith

end SpinGlass.PolarTower
