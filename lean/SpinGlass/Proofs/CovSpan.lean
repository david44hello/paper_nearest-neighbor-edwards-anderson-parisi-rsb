-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Defs.OneSite

/-! The range of the covariance of a finite law is the span of the differences of its atoms. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {k : ℕ} (ν : FiniteLaw k)

private abbrev diffs : Submodule ℝ (Vec k) :=
  Submodule.span ℝ {v | ∃ s ∈ ν.supp, ∃ t ∈ ν.supp, v = s - t}

private theorem centered_mem {s : Vec k} (hs : s ∈ ν.supp) : s - ν.centroid ∈ diffs ν := by
  have hrepr : s - ν.centroid = ∑ t ∈ ν.supp, ν.weight t • (s - t) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ν.total, one_smul,
      FiniteLaw.centroid]
  rw [hrepr]
  exact (diffs ν).sum_mem fun t ht => (diffs ν).smul_mem _ (Submodule.subset_span ⟨s, hs, t, ht, rfl⟩)

private theorem outer_action (u v : Vec k) :
    Matrix.toEuclideanLin (outer u u) v = inner ℝ u v • u := by
  ext i
  simp [Matrix.mulVec, outer, dotProduct, PiLp.inner_apply, mul_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem centered_action (v : Vec k) : Matrix.toEuclideanLin ν.cov v =
    ∑ s ∈ ν.supp, (ν.weight s * inner ℝ s v) • (s - ν.centroid) := by
  have hm : inner ℝ ν.centroid v = ∑ s ∈ ν.supp, ν.weight s * inner ℝ s v := by
    simp [FiniteLaw.centroid, sum_inner, inner_smul_left]
  simp only [FiniteLaw.cov, FiniteLaw.second, map_sub, map_sum, map_smul, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, outer_action, smul_smul, smul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_smul, hm]

theorem centered_variance (v : Vec k) : inner ℝ v (Matrix.toEuclideanLin ν.cov v) =
    ∑ s ∈ ν.supp, ν.weight s * (inner ℝ s v - inner ℝ ν.centroid v) ^ 2 := by
  have hm : inner ℝ ν.centroid v = ∑ s ∈ ν.supp, ν.weight s * inner ℝ s v := by
    simp [FiniteLaw.centroid, sum_inner, inner_smul_left]
  have hz : ∑ s ∈ ν.supp, ν.weight s * (inner ℝ s v - inner ℝ ν.centroid v) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ν.total, one_mul, ← hm, sub_self]
  rw [centered_action, inner_sum]
  calc _ = ∑ s ∈ ν.supp, ν.weight s * (inner ℝ s v - inner ℝ ν.centroid v) ^ 2 +
        (∑ s ∈ ν.supp, ν.weight s * (inner ℝ s v - inner ℝ ν.centroid v)) *
          inner ℝ ν.centroid v := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [inner_smul_right, inner_sub_right, real_inner_comm s v, real_inner_comm ν.centroid v]
        ring
    _ = _ := by rw [hz, zero_mul, add_zero]

theorem cov_posSemidef : ν.cov.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp [FiniteLaw.cov, FiniteLaw.second, outer, Matrix.sum_apply, mul_comm]
  · have h := centered_variance ν (WithLp.toLp 2 x)
    have e : inner ℝ (WithLp.toLp 2 x) (Matrix.toEuclideanLin ν.cov (WithLp.toLp 2 x)) =
        star x ⬝ᵥ ν.cov.mulVec x := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [← e, h]
    exact Finset.sum_nonneg fun s hs => mul_nonneg (ν.pos s hs).le (sq_nonneg _)

/-- The covariance has a positive root. -/
theorem exists_cov_root : ∃ Z : Mat k, Z.PosSemidef ∧ Z * Z = ν.cov := by
  open scoped MatrixOrder in
  exact ⟨CFC.sqrt ν.cov, Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ν.cov),
    CFC.sqrt_mul_sqrt_self ν.cov (cov_posSemidef ν).nonneg⟩

private theorem strict_variance (v : Vec k) (hv : v ∈ diffs ν) (hne : v ≠ 0) :
    0 < inner ℝ v (Matrix.toEuclideanLin ν.cov v) := by
  rw [centered_variance]
  have hn : ∀ s ∈ ν.supp, 0 ≤ ν.weight s * (inner ℝ s v - inner ℝ ν.centroid v) ^ 2 :=
    fun s hs => mul_nonneg (ν.pos s hs).le (sq_nonneg _)
  refine (Finset.sum_nonneg hn).lt_of_ne fun he => hne ?_
  have hconst : ∀ s ∈ ν.supp, inner ℝ s v = inner ℝ ν.centroid v := by
    intro s hs
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp he.symm s hs
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp hz).resolve_left (ν.pos s hs).ne'))
  have hortho : ∀ w ∈ diffs ν, inner ℝ w v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, t, ht, rfl⟩ := hx
      rw [inner_sub_left, hconst s hs, hconst t ht, sub_self]
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact inner_self_eq_zero.mp (hortho v hv)

theorem covariance_span_aux :
    LinearMap.range (Matrix.toEuclideanLin ν.cov) =
      Submodule.span ℝ {v | ∃ s ∈ ν.supp, ∃ t ∈ ν.supp, v = s - t} ∧
    ∀ v ∈ Submodule.span ℝ {v | ∃ s ∈ ν.supp, ∃ t ∈ ν.supp, v = s - t},
      v ≠ 0 → 0 < inner ℝ v (Matrix.toEuclideanLin ν.cov v) := by
  refine ⟨?_, strict_variance ν⟩
  have him : ∀ v, Matrix.toEuclideanLin ν.cov v ∈ diffs ν := by
    intro v
    rw [centered_action]
    exact (diffs ν).sum_mem fun s hs => (diffs ν).smul_mem _ (centered_mem ν hs)
  let T : diffs ν →ₗ[ℝ] diffs ν := (Matrix.toEuclideanLin ν.cov).restrict fun v _ => him v
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun v hv => ?_
    by_contra hn
    have hp := strict_variance ν v.1 v.2 fun h => hn (Subtype.ext h)
    rw [show Matrix.toEuclideanLin ν.cov v.1 = 0 from congrArg Subtype.val hv,
      inner_zero_right] at hp
    exact lt_irrefl _ hp
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact him v
  · intro v hv
    obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj ⟨v, hv⟩
    exact ⟨x.1, congrArg Subtype.val hx⟩

end SpinGlass
