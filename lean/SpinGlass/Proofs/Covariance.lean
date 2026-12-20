-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Vector
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs
variable {k : ℕ}

private def differences (S : Site k) : Submodule ℝ (Spin k) :=
  Submodule.span ℝ {v | ∃ i j, v = S.spin i - S.spin j}

private theorem centered_mem (S : Site k) (i : Fin S.n) :
    S.spin i - S.centroid ∈ differences S := by
  have hrepr : S.spin i - S.centroid = ∑ j, S.weight j • (S.spin i - S.spin j) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, S.mass,
      one_smul, Site.centroid]
  rw [hrepr]
  refine (differences S).sum_mem fun j _ => (differences S).smul_mem _ ?_
  exact Submodule.subset_span ⟨i, j, rfl⟩

private theorem outer_action (u v : Spin k) :
    (Matrix.vecMulVec u u).mulVec v = (dotProduct u v) • u := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum,
    mul_left_comm, mul_comm]

private theorem mean_dot (S : Site k) (v : Spin k) :
    dotProduct S.centroid v = ∑ i, S.weight i * dotProduct (S.spin i) v := by
  simp only [Site.centroid, sum_dotProduct, smul_dotProduct, smul_eq_mul]

private theorem centered_action (S : Site k) (v : Spin k) :
    S.cov.mulVec v =
      ∑ i, (S.weight i * dotProduct (S.spin i) v) • (S.spin i - S.centroid) := by
  simp only [Site.cov, Site.second, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    outer_action, smul_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, mean_dot]

private theorem centered_variance (S : Site k) (v : Spin k) :
    dotProduct v (S.cov.mulVec v) =
      ∑ i, S.weight i * (dotProduct (S.spin i) v - dotProduct S.centroid v)^2 := by
  let m := dotProduct S.centroid v
  have hz : (∑ i, S.weight i * (dotProduct (S.spin i) v - m)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S.mass, one_mul,
      ← mean_dot S, m, sub_self]
  rw [centered_action, dotProduct_sum]
  calc
    _ = (∑ i, S.weight i * (dotProduct (S.spin i) v - m)^2) +
          (∑ i, S.weight i * (dotProduct (S.spin i) v - m)) * m := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, dotProduct_comm v (S.spin i),
          dotProduct_comm v S.centroid]
        dsimp only [m]
        ring
    _ = _ := by rw [hz, zero_mul, add_zero]

private theorem strict_variance (S : Site k) (v : Spin k)
    (hv : v ∈ differences S) (hne : v ≠ 0) : 0 < dotProduct v (S.cov.mulVec v) := by
  rw [centered_variance]
  have hn : ∀ i ∈ Finset.univ, 0 ≤ S.weight i *
      (dotProduct (S.spin i) v - dotProduct S.centroid v)^2 :=
    fun i _ => mul_nonneg (S.pos i).le (sq_nonneg _)
  refine (Finset.sum_nonneg hn).lt_of_ne ?_
  intro he
  have hconst : ∀ i, dotProduct (S.spin i) v = dotProduct S.centroid v := by
    intro i
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp he.symm i (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (S.pos i).ne'))
  have hortho : ∀ w ∈ differences S, dotProduct w v = 0 := by
    intro w hw
    unfold differences at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,j,rfl⟩ := hx
      rw [sub_dotProduct, hconst i, hconst j, sub_self]
    | zero => exact zero_dotProduct _
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  exact hne (dotProduct_self_eq_zero.mp (hortho v hv))

theorem covariance_span {k : ℕ} (S : Site k) :
    Set.range (fun v : Spin k => S.cov.mulVec v) =
      (Submodule.span ℝ {v | ∃ i j, v = S.spin i - S.spin j} : Set (Spin k)) ∧
    ∀ v ∈ Submodule.span ℝ {v | ∃ i j, v = S.spin i - S.spin j},
      v ≠ 0 → 0 < dotProduct v (S.cov.mulVec v) := by
  refine ⟨?_, strict_variance S⟩
  have him : ∀ v : Spin k, S.cov.mulVec v ∈ differences S := by
    intro v
    rw [centered_action]
    exact (differences S).sum_mem fun i _ => (differences S).smul_mem _ (centered_mem S i)
  let L : differences S →ₗ[ℝ] differences S :=
    S.cov.mulVecLin.restrict (fun v _ => him v)
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hz : S.cov.mulVec v.val = 0 := congrArg Subtype.val hv
    apply Subtype.ext
    change v.val = 0
    by_contra hn
    have hp := strict_variance S v.val v.property hn
    rw [hz, dotProduct_zero] at hp
    exact lt_irrefl _ hp
  apply Set.Subset.antisymm
  · rintro _ ⟨v, rfl⟩
    exact him v
  · intro v hv
    obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj ⟨v,hv⟩
    exact ⟨x.val, congrArg Subtype.val hx⟩

end SpinGlass.Vector.Proofs
