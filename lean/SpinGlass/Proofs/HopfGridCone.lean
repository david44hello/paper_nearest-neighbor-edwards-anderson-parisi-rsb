-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfGrid

/-! The grid cone is closed, pointed and generating. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

theorem grid_closedCone (k K : ℕ) : ClosedCone (UGrid.cone k K) := by
  refine ⟨⟨0, fun j => ?_, fun i j _ => ?_⟩, ?_, fun x hx y hy a b ha hb => ⟨fun j => ?_,
    fun i j hij => ?_⟩⟩
  · have : UGrid.block (0 : UGrid k K) j = 0 := by ext a b; simp [UGrid.block]
    rw [this]; exact .zero
  · have : ∀ j, UGrid.block (0 : UGrid k K) j = 0 := fun j => by ext a b; simp [UGrid.block]
    rw [this, this, sub_zero]; exact .zero
  · have h1 : IsClosed {x : UGrid k K | ∀ j, (UGrid.block x j).PosSemidef} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun j => psd_isClosed.preimage (UGrid.block_continuous j)
    have h2 : IsClosed {x : UGrid k K | ∀ i j, i ≤ j →
        (UGrid.block x j - UGrid.block x i).PosSemidef} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        psd_isClosed.preimage ((UGrid.block_continuous j).sub (UGrid.block_continuous i))
    exact h1.inter h2
  · rw [UGrid.block_add, UGrid.block_smul, UGrid.block_smul]
    exact ((hx.1 j).smul ha).add ((hy.1 j).smul hb)
  · have h := ((hx.2 i j hij).smul ha).add ((hy.2 i j hij).smul hb)
    convert h using 1
    simp only [UGrid.block_add, UGrid.block_smul]
    module

theorem grid_pointed (k K : ℕ) : Pointed (UGrid.cone k K) := by
  intro x hx hn
  refine UGrid.block_ext fun j => ?_
  have h0 : UGrid.block (0 : UGrid k K) j = 0 := by ext a b; simp [UGrid.block]
  have hneg : UGrid.block (-x) j = -UGrid.block x j := by ext a b; simp [UGrid.block]
  have h1 := (hx.1 j).trace_nonneg
  have h2 := (hn.1 j).trace_nonneg
  rw [hneg, Matrix.trace_neg] at h2
  have h3 := frob_le_trace (hx.1 j)
  rw [h0]
  exact frob_eq_zero (le_antisymm (by linarith) (frob_nonneg _))

/-- A symmetric matrix is at least minus its norm times the identity. -/
theorem symm_add_psd {A : Mat k} (hA : A.IsSymm) {c : ℝ} (hc : frob A ≤ c) :
    (A + c • (1 : Mat k)).PosSemidef := by
  refine psd_iff.2 ⟨hA.add (Matrix.isSymm_one.smul c), fun v => ?_⟩
  have h1 := abs_le.1 (abs_dotM_le A (outer v v))
  have h2 := frob_le_trace (outer_posSemidef v)
  have h3 := frob_nonneg (outer v v)
  rw [dotM_add_left, dotM_smul_left, dotM_comm 1, ← trace_eq_dotM]
  nlinarith [frob_nonneg A]

/-- The grid point with given symmetric blocks. -/
def UGrid.ofBlocks {K : ℕ} (A : Fin K → Mat k) (h : ∀ j, (A j).IsSymm) : UGrid k K :=
  ⟨WithLp.toLp 2 fun e => (Real.sqrt K)⁻¹ * A e.1 e.2.1 e.2.2, fun j a b => by
    simp only [(h j).apply b a]⟩

theorem UGrid.block_ofBlocks {K : ℕ} (A : Fin K → Mat k) (h : ∀ j, (A j).IsSymm) (j : Fin K) :
    UGrid.block (UGrid.ofBlocks A h) j = A j := by
  have hK : (0 : ℝ) < K := by exact_mod_cast j.pos
  ext a b
  simp only [UGrid.block, UGrid.ofBlocks, Matrix.of_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hK).ne', one_mul]

theorem grid_generating (k K : ℕ) : Generating (UGrid.cone k K) := by
  refine eq_univ_of_forall fun z => subset_closure ?_
  set M := ∑ i, frob (UGrid.block z i) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => frob_nonneg _
  have hle : ∀ j, frob (UGrid.block z j) ≤ M := fun j =>
    Finset.single_le_sum (f := fun i => frob (UGrid.block z i)) (fun _ _ => frob_nonneg _)
      (Finset.mem_univ j)
  let w : UGrid k K := UGrid.ofBlocks (fun j => (((j : ℝ) + 1) * (2 * M)) • (1 : Mat k))
    fun j => Matrix.isSymm_one.smul _
  have hw : ∀ j, UGrid.block w j = (((j : ℝ) + 1) * (2 * M)) • (1 : Mat k) := fun j =>
    UGrid.block_ofBlocks _ _ j
  have hj0 : ∀ j : Fin K, (0 : ℝ) ≤ j := fun j => Nat.cast_nonneg _
  refine ⟨z + w, ⟨fun j => ?_, fun i j hij => ?_⟩, w, ⟨fun j => ?_, fun i j hij => ?_⟩, by simp⟩
  · rw [UGrid.block_add, hw]
    exact symm_add_psd (UGrid.block_symm z j) ((hle j).trans (by nlinarith [hj0 j]))
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [sub_self]; exact .zero
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast Fin.lt_def.1 hlt
    have he : UGrid.block (z + w) j - UGrid.block (z + w) i
        = (UGrid.block z j - UGrid.block z i) + (((j : ℝ) - i) * (2 * M)) • (1 : Mat k) := by
      rw [UGrid.block_add, UGrid.block_add, hw, hw]; module
    rw [he]
    refine symm_add_psd ((UGrid.block_symm z j).sub (UGrid.block_symm z i)) ?_
    refine (frob_sub_le _ _).trans ((add_le_add (hle j) (hle i)).trans ?_)
    nlinarith
  · rw [hw]; exact Matrix.PosSemidef.one.smul (by have := hj0 j; positivity)
  · have h1 : (i : ℝ) ≤ j := by exact_mod_cast Fin.le_def.1 hij
    rw [hw, hw, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (by nlinarith)

end SpinGlass
