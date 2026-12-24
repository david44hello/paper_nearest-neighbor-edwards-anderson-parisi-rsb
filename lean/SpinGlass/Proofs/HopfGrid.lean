-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfCone

/-! Algebra of the lift `L_K` and the projection `P_K`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

namespace UGrid
variable {K : ℕ}

theorem cell_meas (j : Fin K) : MeasurableSet (cell K j) := measurableSet_Ico

theorem mem_cell_iff(hK : 0 < K) (j : Fin K) (s : ℝ) :
    s ∈ cell K j ↔ (j : ℝ) ≤ s * K ∧ s * K < (j : ℝ) + 1 := by
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [cell, mem_Ico, div_le_iff₀ hpos, lt_div_iff₀ hpos]

theorem cell_subset (j : Fin K) : cell K j ⊆ unitTime := by
  have hK : 0 < K := j.pos
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  intro s hs
  rw [mem_cell_iff hK] at hs
  have h1 : (j : ℝ) + 1 ≤ K := by exact_mod_cast j.2
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  exact ⟨by by_contra h; push Not at h; nlinarith [hs.1],
    by by_contra h; push Not at h; nlinarith [hs.2]⟩

theorem cell_unique {i j : Fin K} {s : ℝ} (hi : s ∈ cell K i) (hj : s ∈ cell K j) : i = j := by
  rw [mem_cell_iff i.pos] at hi hj
  have h1 : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := lt_of_le_of_lt hi.1 hj.2
  have h2 : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := lt_of_le_of_lt hj.1 hi.2
  have h1' : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h1
  have h2' : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast h2
  exact Fin.ext (by omega)

theorem exists_cell (hK : 0 < K) {s : ℝ} (hs : s ∈ unitTime) : ∃ j : Fin K, s ∈ cell K j := by
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  have h0 : 0 ≤ s * K := mul_nonneg hs.1 hpos.le
  have hlt : ⌊s * K⌋₊ < K := by
    rw [Nat.floor_lt h0]; nlinarith [hs.2]
  exact ⟨⟨_, hlt⟩, (mem_cell_iff hK _ _).2 ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩⟩

theorem unitTime_eq (hK : 0 < K) : unitTime = ⋃ j : Fin K, cell K j := by
  ext s
  simp only [mem_iUnion]
  exact ⟨fun hs => exists_cell hK hs, fun ⟨j, hj⟩ => cell_subset j hj⟩

theorem lift_apply (x : UGrid k K) {j : Fin K} {s : ℝ} (hs : s ∈ cell K j) :
    lift x s = block x j := by
  unfold lift
  rw [Finset.sum_eq_single j (fun i _ hij =>
    indicator_of_notMem (fun hi => hij (cell_unique hi hs)) _) (by simp)]
  exact indicator_of_mem hs _

theorem lift_outside (x : UGrid k K) {s : ℝ} (hs : s ∉ unitTime) : lift x s = 0 :=
  Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun h => hs (cell_subset j h)) _

theorem block_symm (x : UGrid k K) (j : Fin K) : (block x j).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, block, Matrix.of_apply, x.2 j b a]
theorem block_add (x y : UGrid k K) (j : Fin K) : block (x + y) j = block x j + block y j := by
  ext a b; simp [block, mul_add]
theorem block_sub (x y : UGrid k K) (j : Fin K) : block (x - y) j = block x j - block y j := by
  ext a b; simp [block, mul_sub]
theorem block_smul (c : ℝ) (x : UGrid k K) (j : Fin K) : block (c • x) j = c • block x j := by
  ext a b; simp [block, mul_left_comm]
theorem block_ext {x y : UGrid k K} (h : ∀ j, block x j = block y j) : x = y := by
  refine Subtype.ext (PiLp.ext fun e => ?_)
  obtain ⟨j, a, b⟩ := e
  have hK : (0 : ℝ) < K := by exact_mod_cast j.pos
  have h1 := congrFun (congrFun (h j) a) b
  simp only [block, Matrix.of_apply] at h1
  exact mul_left_cancel₀ (Real.sqrt_pos.2 hK).ne' h1
theorem block_continuous (j : Fin K) : Continuous fun x : UGrid k K => block x j := by
  unfold block
  refine continuous_matrix fun a b => ?_
  simp only [Matrix.of_apply]
  exact continuous_const.mul ((PiLp.continuous_apply 2 _ (j, a, b)).comp continuous_subtype_val)

theorem lift_add (x y : UGrid k K) : lift (x + y) = lift x + lift y := by
  funext s
  simp only [lift, Pi.add_apply, block_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    by_cases h : s ∈ cell K j <;> simp [h]
theorem lift_sub (x y : UGrid k K) : lift (x - y) = lift x - lift y := by
  funext s
  simp only [lift, Pi.sub_apply, block_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    by_cases h : s ∈ cell K j <;> simp [h]
theorem lift_smul (c : ℝ) (x : UGrid k K) : lift (c • x) = c • lift x := by
  funext s
  simp only [lift, Pi.smul_apply, block_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    by_cases h : s ∈ cell K j <;> simp [h]
theorem lift_cases (x : UGrid k K) (s : ℝ) :
    lift x s = 0 ∨ ∃ j, s ∈ cell K j ∧ lift x s = block x j := by
  by_cases h : ∃ j, s ∈ cell K j
  · obtain ⟨j, hj⟩ := h; exact Or.inr ⟨j, hj, lift_apply x hj⟩
  · push Not at h
    exact Or.inl (Finset.sum_eq_zero fun j _ => indicator_of_notMem (h j) _)
theorem lift_symm (x : UGrid k K) (s : ℝ) : (lift x s).IsSymm := by
  rcases lift_cases x s with h | ⟨j, -, h⟩
  · rw [h]; exact Matrix.isSymm_zero
  · rw [h]; exact block_symm x j
theorem lift_l2 (x : UGrid k K) : L2P (lift x) := by
  intro a b
  have he : (fun s => lift x s a b) =
      fun s => ∑ j, (cell K j).indicator (fun _ => block x j a b) s := by
    funext s
    simp only [lift, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases h : s ∈ cell K j <;> simp [h]
  rw [he]
  exact memLp_finsetSum _ fun j _ => (memLp_const _).indicator (cell_meas j).nullMeasurableSet

/-- An integral over the time interval is the sum over the cells. -/
theorem integral_cells (hK : 0 < K) {f : ℝ → ℝ} (hf : IntegrableOn f unitTime) :
    ∫ s in unitTime, f s = ∑ j : Fin K, ∫ s in cell K j, f s := by
  rw [unitTime_eq hK, integral_iUnion_fintype (fun _ => (cell_meas _)) (fun i j hij =>
    Set.disjoint_left.2 fun s hi hj => hij (cell_unique hi hj))
    fun j => hf.mono_set (cell_subset j)]

/-- The blocks of `P_K q` are the cell averages. -/
theorem block_proj {q : Path k} (hq : ∀ s, (q s).IsSymm) (j : Fin K) (a b : Fin k) :
    block (proj K q) j a b = K * ∫ s in cell K j, q s a b := by
  have hsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (Nat.cast_nonneg K)
  have h : ∀ s, (q s a b + q s b a) / 2 = q s a b := by
    intro s; rw [(hq s).apply a b]; ring
  simp only [block, proj, Matrix.of_apply, h]
  rw [← mul_assoc, hsq]

/-- The pairing of a cell average with a matrix. -/
theorem dotM_block_proj {q : Path k} (h2 : L2P q) (hq : ∀ s, (q s).IsSymm) (j : Fin K)
    (A : Mat k) : dotM (block (proj K q) j) A = K * ∫ s in cell K j, dotM (q s) A := by
  have hi : ∀ a b, IntegrableOn (fun s => q s a b * A a b) (cell K j) := fun a b =>
    (((h2 a b).integrable one_le_two).mono_measure
      (Measure.restrict_mono (cell_subset j) le_rfl)).mul_const _
  simp only [dotM, block_proj hq]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_mul_const, mul_assoc]

/-- `P_K` is the adjoint of `L_K`. -/
theorem pair_lift (hK : 0 < K) {z : Path k} (hz : L2P z) (hs : ∀ s, (z s).IsSymm)
    (x : UGrid k K) : pair z (lift x) = inner ℝ (proj K z) x := by
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [pair, integral_cells hK (dotM_integrable hz (lift_l2 x)), inner_eq hK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotM_block_proj hz hs, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  exact setIntegral_congr_fun (cell_meas _) fun s hs => by simp only [lift_apply x hs]

theorem cell_volume (hK : 0 < K) (j : Fin K) : volume.real (cell K j) = (K : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [cell, Real.volume_real_Ico_of_le (by gcongr; linarith)]
  field_simp; ring

theorem proj_lift (hK : 0 < K) (x : UGrid k K) : proj K (lift x) = x := by
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  refine block_ext fun j => ?_
  ext a b
  rw [block_proj (lift_symm x), setIntegral_congr_fun (g := fun _ => block x j a b)
    (cell_meas _) fun s hs => by simp only [lift_apply x hs], setIntegral_const,
    cell_volume hK, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
theorem pair_lift_lift (hK : 0 < K) (x y : UGrid k K) :
    pair (lift x) (lift y) = inner ℝ x y := by
  rw [pair_lift hK (lift_l2 x) (lift_symm x), proj_lift hK]
theorem normTwo_lift (hK : 0 < K) (x : UGrid k K) : normTwo (lift x) = ‖x‖ := by
  rw [normTwo, pair_lift_lift hK, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
theorem pathEnergy_lift (hK : 0 < K) (ξ : Mat k → ℝ) (x : UGrid k K) :
    pathEnergy ξ (lift x) = energy ξ K x := by
  have hc : ∀ j : Fin K, EqOn (fun s => ξ (lift x s)) (fun _ => ξ (block x j)) (cell K j) :=
    fun j s hs => by simp only [lift_apply x hs]
  have hi : IntegrableOn (fun s => ξ (lift x s)) unitTime := by
    rw [unitTime_eq hK, integrableOn_finite_iUnion]
    intro j
    rw [integrableOn_congr_fun (hc j) (cell_meas _)]
    exact integrableOn_const (by simp [cell])
  rw [pathEnergy, integral_cells hK hi, energy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [setIntegral_congr_fun (cell_meas _) (hc j), setIntegral_const, cell_volume hK,
    smul_eq_mul]
end UGrid

end SpinGlass
