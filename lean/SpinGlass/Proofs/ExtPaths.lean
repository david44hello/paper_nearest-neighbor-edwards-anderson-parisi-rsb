-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Defs.OneSite

/-! Integrals of matrix paths. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Set Filter Topology
namespace SpinGlass
variable {k : ℕ}

/-- Paths with square-integrable entries. -/
def SqPath (u : Path k) : Prop := ∀ i j, MemLp (fun s => u s i j) 2 (volume.restrict unitTime)
/-- Paths with integrable entries. -/
def IntPath (u : Path k) : Prop := ∀ i j, Integrable (fun s => u s i j) (volume.restrict unitTime)

private theorem dotM_nonneg (A : Mat k) : 0 ≤ dotM A A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem dotM_comm (A B : Mat k) : dotM A B = dotM B A := by
  simp only [dotM, mul_comm]

private theorem dotM_sub_right (A B C : Mat k) : dotM A (B - C) = dotM A B - dotM A C := by
  simp only [dotM, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem frob_nonneg (A : Mat k) : 0 ≤ frob A := Real.sqrt_nonneg _

private theorem frob_sq (A : Mat k) : frob A ^ 2 = dotM A A := Real.sq_sqrt (dotM_nonneg A)

private theorem entry_sq_le_dotM (A : Mat k) (i j : Fin k) : A i j ^ 2 ≤ dotM A A := by
  rw [dotM]
  calc A i j ^ 2
      = A i j * A i j := sq (A i j)
    _ ≤ ∑ j', A i j' * A i j' :=
        Finset.single_le_sum (fun j' _ => mul_self_nonneg (A i j')) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', A i' j' * A i' j' :=
        Finset.single_le_sum
          (fun i' _ => Finset.sum_nonneg fun j' _ => mul_self_nonneg (A i' j'))
          (Finset.mem_univ i)

private theorem abs_entry_le_frob (A : Mat k) (i j : Fin k) : |A i j| ≤ frob A := by
  rw [frob, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (entry_sq_le_dotM A i j)

private theorem frob_le_sum_abs (A : Mat k) : frob A ≤ ∑ i, ∑ j, |A i j| := by
  have hnonneg : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, |A i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [frob, Real.sqrt_le_left hnonneg, sq, Finset.sum_mul, dotM]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hle : |A i j| ≤ ∑ i' : Fin k, ∑ j' : Fin k, |A i' j'| :=
    le_trans (Finset.single_le_sum (fun j' _ => abs_nonneg (A i j')) (Finset.mem_univ j))
      (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => abs_nonneg (A i' j'))
        (Finset.mem_univ i))
  calc A i j * A i j
      = |A i j| * |A i j| := by rw [← sq, ← sq_abs, sq]
    _ ≤ |A i j| * ∑ i', ∑ j', |A i' j'| := mul_le_mul_of_nonneg_left hle (abs_nonneg _)

private theorem sq_le_mul_of_quad_nonneg {a b c : ℝ} (ha0 : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c) : b ^ 2 ≤ a * c := by
  by_cases ha : a = 0
  · have hb : b = 0 := by
      by_contra hb
      have h2b : (2 * b : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hb
      have hinv : (2 * b) * (2 * b)⁻¹ = 1 := mul_inv_cancel₀ h2b
      have ht := h (-(c + 1) * (2 * b)⁻¹)
      rw [ha] at ht
      have hcalc :
          0 * (-(c + 1) * (2 * b)⁻¹) ^ 2 + 2 * b * (-(c + 1) * (2 * b)⁻¹) + c = -1 := by
        calc 0 * (-(c + 1) * (2 * b)⁻¹) ^ 2 + 2 * b * (-(c + 1) * (2 * b)⁻¹) + c
            = -((2 * b) * (2 * b)⁻¹) * (c + 1) + c := by ring
          _ = -1 * (c + 1) + c := by rw [hinv]
          _ = -1 := by ring
      linarith
    simp [ha, hb]
  · have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
    have ht := h (-b * a⁻¹)
    have hmul : 0 ≤ a * (a * (-b * a⁻¹) ^ 2 + 2 * b * (-b * a⁻¹) + c) := mul_nonneg ha0 ht
    have hcalc : a * (a * (-b * a⁻¹) ^ 2 + 2 * b * (-b * a⁻¹) + c) = a * c - b ^ 2 := by
      calc a * (a * (-b * a⁻¹) ^ 2 + 2 * b * (-b * a⁻¹) + c)
          = (a * a⁻¹) ^ 2 * b ^ 2 - 2 * (a * a⁻¹) * b ^ 2 + a * c := by ring
        _ = 1 ^ 2 * b ^ 2 - 2 * 1 * b ^ 2 + a * c := by rw [hinv]
        _ = a * c - b ^ 2 := by ring
    linarith

private theorem dotM_lin_expand (A B : Mat k) (t : ℝ) :
    dotM (t • A + B) (t • A + B) = dotM A A * t ^ 2 + 2 * dotM A B * t + dotM B B := by
  simp only [dotM, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h : ∀ i j : Fin k,
      (t * A i j + B i j) * (t * A i j + B i j) =
        A i j * A i j * t ^ 2 + (2 * (A i j * B i j) * t + B i j * B i j) := by
    intro i j; ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private theorem abs_dotM_le (A B : Mat k) : |dotM A B| ≤ frob A * frob B := by
  have hsq : (dotM A B) ^ 2 ≤ dotM A A * dotM B B :=
    sq_le_mul_of_quad_nonneg (dotM_nonneg A) fun t => by
      rw [← dotM_lin_expand]
      exact dotM_nonneg _
  rw [frob, frob, ← Real.sqrt_mul (dotM_nonneg A), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private theorem frob_add_le (A B : Mat k) : frob (A + B) ≤ frob A + frob B := by
  rw [frob, Real.sqrt_le_left (add_nonneg (frob_nonneg A) (frob_nonneg B))]
  have hexp : dotM (A + B) (A + B) = dotM A A + 2 * dotM A B + dotM B B := by
    simpa using dotM_lin_expand A B 1
  have hcs : dotM A B ≤ frob A * frob B := le_trans (le_abs_self _) (abs_dotM_le A B)
  rw [hexp, add_sq, frob_sq, frob_sq]
  linarith [mul_assoc (2 : ℝ) (frob A) (frob B)]

private theorem dotM_mul_le (A B : Mat k) : dotM (A * B) (A * B) ≤ dotM A A * dotM B B := by
  calc dotM (A * B) (A * B)
      = ∑ i, ∑ j, (∑ l, A i l * B l j) ^ 2 := by
        simp only [dotM, Matrix.mul_apply, sq]
    _ ≤ ∑ i, ∑ j, (∑ l, A i l ^ 2) * (∑ l, B l j ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => A i l) (fun l => B l j)
    _ = (∑ i, ∑ l, A i l ^ 2) * (∑ j, ∑ l, B l j ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = dotM A A * dotM B B := by
        congr 1
        · simp only [dotM, sq]
        · rw [Finset.sum_comm]
          simp only [dotM, sq]

private theorem dotM_compress_le (W A : Mat k) :
    dotM (W * A * W) (W * A * W) ≤ dotM W W ^ 2 * dotM A A := by
  calc dotM (W * A * W) (W * A * W)
      ≤ dotM (W * A) (W * A) * dotM W W := dotM_mul_le (W * A) W
    _ ≤ (dotM W W * dotM A A) * dotM W W :=
        mul_le_mul_of_nonneg_right (dotM_mul_le W A) (dotM_nonneg W)
    _ = dotM W W ^ 2 * dotM A A := by ring

private theorem psd_symm {A : Mat k} (hA : A.PosSemidef) (i j : Fin k) : A i j = A j i := by
  have h := congr_fun (congr_fun hA.1 j) i
  simpa [Matrix.conjTranspose_apply] using h

private theorem psd_quad_nonneg {A : Mat k} (hA : A.PosSemidef) (x : Fin k → ℝ) :
    0 ≤ ∑ i, x i * ∑ j, A i j * x j := by
  let x' : Fin k →₀ ℝ := Finsupp.equivFunOnFinite.symm x
  have hx' : ∀ i, x' i = x i := fun i => by simp [x']
  have hsupp : ∀ (g : Fin k → ℝ), (∀ i, x' i = 0 → g i = 0) →
      ∑ i ∈ x'.support, g i = ∑ i : Fin k, g i := fun g hg =>
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      hg i (by simpa [Finsupp.mem_support_iff] using hi)
  have h := hA.2 x'
  refine le_trans h (le_of_eq ?_)
  try simp only [Finsupp.sum]
  try simp only [star_trivial]
  rw [hsupp]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    rw [hsupp]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hx']
      ring
    · intro j hj; simp [hj]
  · intro i hi; simp [hi]

private theorem quad_eval_single (A : Mat k) (i : Fin k) :
    (∑ m, (if m = i then (1 : ℝ) else 0) *
      ∑ n, A m n * (if n = i then (1 : ℝ) else 0)) = A i i := by
  have hinner : ∀ m : Fin k, (∑ n, A m n * (if n = i then (1 : ℝ) else 0)) = A m i := fun m => by
    simp [mul_ite]
  simp_rw [hinner]
  simp [ite_mul]

private theorem quad_eval_pair (A : Mat k) (i j : Fin k) (t : ℝ) :
    (∑ m, ((if m = i then t else 0) + (if m = j then 1 else 0)) *
      ∑ n, A m n * ((if n = i then t else 0) + (if n = j then 1 else 0))) =
    A i i * t ^ 2 + (A i j + A j i) * t + A j j := by
  have hinner : ∀ m : Fin k,
      (∑ n, A m n * ((if n = i then t else 0) + (if n = j then 1 else 0))) =
        A m i * t + A m j := fun m => by
    simp [mul_add, Finset.sum_add_distrib, mul_ite]
  simp_rw [hinner]
  simp [add_mul, Finset.sum_add_distrib, ite_mul]
  ring

private theorem psd_diag_nonneg {A : Mat k} (hA : A.PosSemidef) (i : Fin k) : 0 ≤ A i i := by
  have h := psd_quad_nonneg hA (fun m => if m = i then 1 else 0)
  rwa [quad_eval_single] at h

private theorem psd_two_by_two {A : Mat k} (hA : A.PosSemidef) (i j : Fin k) (t : ℝ) :
    0 ≤ A i i * t ^ 2 + 2 * A i j * t + A j j := by
  have h := psd_quad_nonneg hA (fun m => (if m = i then t else 0) + (if m = j then 1 else 0))
  rw [quad_eval_pair, psd_symm hA j i] at h
  linarith

private theorem volume_unitTime : volume unitTime = 1 := by
  rw [unitTime, Real.volume_Ico]
  norm_num

private theorem isProbabilityMeasure_unitTime :
    IsProbabilityMeasure (volume.restrict unitTime) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitTime]⟩

private theorem setIntegral_const_unitTime (c : ℝ) : (∫ _ in unitTime, c) = c := by
  simp [setIntegral_const, Measure.real, volume_unitTime]

private theorem orderedPath_quad_monotoneOn {q : Path k} (hq : OrderedPath q) (x : Fin k → ℝ) :
    MonotoneOn (fun s => ∑ i, x i * ∑ j, q s i j * x j) unitTime := by
  intro s hs r hr hsr
  have hdiff := psd_quad_nonneg (hq.2.2 s hs r hr hsr) x
  have hsub : (∑ i, x i * ∑ j, (q r - q s) i j * x j) =
      (∑ i, x i * ∑ j, q r i j * x j) - (∑ i, x i * ∑ j, q s i j * x j) := by
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  linarith

private theorem orderedPath_aestronglyMeasurable {q : Path k} (hq : OrderedPath q)
    (i j : Fin k) :
    AEStronglyMeasurable (fun s => q s i j) (volume.restrict unitTime) := by
  have hmeas_unit : MeasurableSet unitTime := measurableSet_Ico
  have h1 : AEMeasurable
      (fun s => ∑ m, ((if m = i then (1 : ℝ) else 0) + (if m = j then 1 else 0)) *
        ∑ n, q s m n * ((if n = i then (1 : ℝ) else 0) + (if n = j then 1 else 0)))
      (volume.restrict unitTime) :=
    aemeasurable_restrict_of_monotoneOn hmeas_unit (orderedPath_quad_monotoneOn hq _)
  have h2 : AEMeasurable
      (fun s => ∑ m, (if m = i then (1 : ℝ) else 0) *
        ∑ n, q s m n * (if n = i then (1 : ℝ) else 0))
      (volume.restrict unitTime) :=
    aemeasurable_restrict_of_monotoneOn hmeas_unit (orderedPath_quad_monotoneOn hq _)
  have h3 : AEMeasurable
      (fun s => ∑ m, (if m = j then (1 : ℝ) else 0) *
        ∑ n, q s m n * (if n = j then (1 : ℝ) else 0))
      (volume.restrict unitTime) :=
    aemeasurable_restrict_of_monotoneOn hmeas_unit (orderedPath_quad_monotoneOn hq _)
  have hcomb : AEStronglyMeasurable
      (fun s => (1 / 2 : ℝ) *
        ((∑ m, ((if m = i then (1 : ℝ) else 0) + (if m = j then 1 else 0)) *
          ∑ n, q s m n * ((if n = i then (1 : ℝ) else 0) + (if n = j then 1 else 0))) -
        (∑ m, (if m = i then (1 : ℝ) else 0) *
          ∑ n, q s m n * (if n = i then (1 : ℝ) else 0)) -
        (∑ m, (if m = j then (1 : ℝ) else 0) *
          ∑ n, q s m n * (if n = j then (1 : ℝ) else 0))))
      (volume.restrict unitTime) :=
    (((h1.sub h2).sub h3).const_mul (1 / 2 : ℝ)).aestronglyMeasurable
  refine hcomb.congr (ae_restrict_of_forall_mem hmeas_unit fun s hs => ?_)
  dsimp only
  have hpair := quad_eval_pair (q s) i j 1
  simp only [one_pow, mul_one] at hpair
  have hsi := quad_eval_single (q s) i
  have hsj := quad_eval_single (q s) j
  have hsym := psd_symm (hq.2.1 s hs).2 j i
  linarith

private theorem aestronglyMeasurable_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = f a + (fun x => ∑ i ∈ s, f i x) :=
      funext fun x => by simp only [Finset.sum_insert ha, Pi.add_apply]
    rw [heq]
    exact h1.add h2

private theorem memLp_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (MemLp.zero : MemLp (0 : ℝ → ℝ) 2 μ)
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = f a + (fun x => ∑ i ∈ s, f i x) :=
      funext fun x => by simp only [Finset.sum_insert ha, Pi.add_apply]
    rw [heq]
    exact h1.add h2

private theorem integrable_fun_add {f g : ℝ → ℝ} {μ : Measure ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun s => f s + g s) μ := by
  have heq : (fun s => f s + g s) = f + g := funext fun s => (Pi.add_apply f g s).symm
  rw [heq]
  exact hf.add hg

private theorem integrable_fun_sub {f g : ℝ → ℝ} {μ : Measure ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun s => f s - g s) μ := by
  have heq : (fun s => f s - g s) = f - g := funext fun s => (Pi.sub_apply f g s).symm
  rw [heq]
  exact hf.sub hg

private theorem sqPath_integrable_dotM {u v : Path k} (hu : SqPath u) (hv : SqPath v) :
    Integrable (fun s => dotM (u s) (v s)) (volume.restrict unitTime) := by
  simp only [dotM]
  exact integrable_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ => (hu i j).integrable_mul (hv i j)

private theorem pair_self_nonneg (u : Path k) : 0 ≤ pair u u :=
  integral_nonneg fun s => dotM_nonneg (u s)

private theorem intPath_sub {u v : Path k} (hu : IntPath u) (hv : IntPath v) : IntPath (u - v) :=
  fun i j => (hu i j).sub (hv i j)

private theorem sqPath_int {u : Path k} (hu : SqPath u) : IntPath u := by
  haveI : IsProbabilityMeasure (volume.restrict unitTime) := isProbabilityMeasure_unitTime
  exact fun i j => (hu i j).integrable (by norm_num)

private theorem intPath_integrable_frob {u : Path k} (hu : IntPath u) :
    Integrable (fun s => frob (u s)) (volume.restrict unitTime) := by
  have hmeas : AEStronglyMeasurable (fun s => frob (u s)) (volume.restrict unitTime) := by
    have hdot : AEStronglyMeasurable (fun s => dotM (u s) (u s)) (volume.restrict unitTime) := by
      simp only [dotM]
      exact aestronglyMeasurable_finset_sum _ fun i _ =>
        aestronglyMeasurable_finset_sum _ fun j _ =>
          (hu i j).aestronglyMeasurable.mul (hu i j).aestronglyMeasurable
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hdot
  have hmaj : Integrable (fun s => ∑ i, ∑ j, |u s i j|) (volume.restrict unitTime) :=
    integrable_finset_sum _ fun i _ =>
      integrable_finset_sum _ fun j _ => by
        simpa only [Real.norm_eq_abs] using (hu i j).norm
  refine hmaj.mono' hmeas (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (frob_nonneg (u s))]
  exact frob_le_sum_abs (u s)

private theorem sqPath_compress (W : Mat k) {u : Path k} (hu : SqPath u) :
    SqPath (fun s => W * u s * W) := by
  intro i j
  have hcomp_eq : ∀ s, (W * u s * W) i j = ∑ b, ∑ a, (W i a * W b j) * u s a b := by
    intro s
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  simp_rw [hcomp_eq]
  exact memLp_finset_sum_aux _ fun b _ =>
    memLp_finset_sum_aux _ fun a _ => (hu a b).const_mul (W i a * W b j)

/-- A positive semidefinite matrix is bounded by its trace. -/
theorem frob_le_trace_h4 {A : Mat k} (hA : A.PosSemidef) : frob A ≤ A.trace := by
  have htr_eq : A.trace = ∑ i : Fin k, A i i := rfl
  have htr : 0 ≤ A.trace := by
    rw [htr_eq]
    exact Finset.sum_nonneg fun i _ => psd_diag_nonneg hA i
  have hdot : dotM A A ≤ A.trace ^ 2 := by
    rw [dotM, htr_eq, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsq := sq_le_mul_of_quad_nonneg (psd_diag_nonneg hA i) (psd_two_by_two hA i j)
    simpa only [sq] using hsq
  exact (Real.sqrt_le_left htr).mpr hdot

theorem Q1.int {q : Path k} (hq : Q1 q) : IntPath q := by
  intro i j
  refine hq.2.mono' (orderedPath_aestronglyMeasurable hq.1 i j)
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs]
  exact abs_entry_le_frob (q s) i j

theorem Q2.sq {q : Path k} (hq : Q2 q) : SqPath q := by
  intro i j
  have hf := orderedPath_aestronglyMeasurable hq.1.1 i j
  rw [memLp_two_iff_integrable_sq hf]
  have hsq_meas : AEStronglyMeasurable (fun s => q s i j ^ 2) (volume.restrict unitTime) := by
    have heq : (fun s => q s i j ^ 2) = (fun s => q s i j) * (fun s => q s i j) :=
      funext fun s => by simp only [Pi.mul_apply]; ring
    rw [heq]
    exact hf.mul hf
  refine hq.2.mono' hsq_meas
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact entry_sq_le_dotM (q s) i j

/-- A bounded ordered path. -/
theorem OrderedPath.sq_of_le {q : Path k} (hq : OrderedPath q) {D : Mat k}
    (hD : ∀ s ∈ unitTime, (D - q s).PosSemidef) : SqPath q := by
  haveI : IsProbabilityMeasure (volume.restrict unitTime) := isProbabilityMeasure_unitTime
  intro i j
  refine MemLp.of_bound (orderedPath_aestronglyMeasurable hq i j) D.trace
    (ae_restrict_of_forall_mem measurableSet_Ico fun s hs => ?_)
  have htr_le : (q s).trace ≤ D.trace := by
    have hdiff : 0 ≤ (D - q s).trace :=
      Finset.sum_nonneg fun m _ => psd_diag_nonneg (hD s hs) m
    have hsub : (D - q s).trace = D.trace - (q s).trace := by
      change (∑ m : Fin k, (D - q s) m m) = (∑ m : Fin k, D m m) - (∑ m : Fin k, q s m m)
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib]
    linarith
  rw [Real.norm_eq_abs]
  exact le_trans (abs_entry_le_frob (q s) i j)
    (le_trans (frob_le_trace_h4 (hq.2.1 s hs).2) htr_le)

theorem SqPath.sub {u v : Path k} (hu : SqPath u) (hv : SqPath v) : SqPath (u - v) :=
  fun i j => (hu i j).sub (hv i j)

theorem pair_sub_right_h4 {u v w : Path k} (hu : SqPath u) (hv : SqPath v) (hw : SqPath w) :
    pair u (v - w) = pair u v - pair u w := by
  simp only [pair, Pi.sub_apply, dotM_sub_right]
  exact integral_sub (sqPath_integrable_dotM hu hv) (sqPath_integrable_dotM hu hw)

theorem pair_comm_h4 (u v : Path k) : pair u v = pair v u := by
  simp only [pair, dotM_comm]

theorem abs_pair_le_h4 {u v : Path k} (hu : SqPath u) (hv : SqPath v) :
    |pair u v| ≤ normTwo u * normTwo v := by
  have hquad : ∀ t : ℝ, 0 ≤ pair u u * t ^ 2 + 2 * pair u v * t + pair v v := by
    intro t
    have h1 : Integrable (fun s => dotM (u s) (u s) * t ^ 2) (volume.restrict unitTime) :=
      (sqPath_integrable_dotM hu hu).mul_const (t ^ 2)
    have h2 : Integrable (fun s => 2 * dotM (u s) (v s) * t) (volume.restrict unitTime) :=
      ((sqPath_integrable_dotM hu hv).const_mul 2).mul_const t
    have h3 : Integrable (fun s => dotM (v s) (v s)) (volume.restrict unitTime) :=
      sqPath_integrable_dotM hv hv
    have hint :
        (∫ s in unitTime, dotM (t • u s + v s) (t • u s + v s)) =
          pair u u * t ^ 2 + 2 * pair u v * t + pair v v := by
      simp_rw [dotM_lin_expand]
      rw [integral_add (integrable_fun_add h1 h2) h3, integral_add h1 h2,
        integral_mul_const, integral_mul_const, integral_const_mul]
      simp only [pair]
    rw [← hint]
    exact integral_nonneg fun s => dotM_nonneg _
  have hsq : (pair u v) ^ 2 ≤ pair u u * pair v v :=
    sq_le_mul_of_quad_nonneg (pair_self_nonneg u) hquad
  rw [normTwo, normTwo, ← Real.sqrt_mul (pair_self_nonneg u), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private theorem normTwo_add_le_aux {a b : Path k} (ha : SqPath a) (hb : SqPath b) :
    normTwo (a + b) ≤ normTwo a + normTwo b := by
  have hnonneg : 0 ≤ normTwo a + normTwo b :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [normTwo, Real.sqrt_le_left hnonneg]
  have haa := sqPath_integrable_dotM ha ha
  have hab := sqPath_integrable_dotM ha hb
  have hbb := sqPath_integrable_dotM hb hb
  have hexp : pair (a + b) (a + b) = pair a a + 2 * pair a b + pair b b := by
    have hpt : ∀ s, dotM ((a + b) s) ((a + b) s) =
        dotM (a s) (a s) + 2 * dotM (a s) (b s) + dotM (b s) (b s) := fun s => by
      simpa [Pi.add_apply] using dotM_lin_expand (a s) (b s) 1
    simp only [pair]
    simp_rw [hpt]
    rw [integral_add (integrable_fun_add haa (hab.const_mul 2)) hbb,
      integral_add haa (hab.const_mul 2), integral_const_mul]
  have hcs : pair a b ≤ normTwo a * normTwo b :=
    le_trans (le_abs_self _) (abs_pair_le_h4 ha hb)
  have hna : normTwo a ^ 2 = pair a a := Real.sq_sqrt (pair_self_nonneg a)
  have hnb : normTwo b ^ 2 = pair b b := Real.sq_sqrt (pair_self_nonneg b)
  rw [hexp, add_sq, hna, hnb]
  linarith [mul_assoc (2 : ℝ) (normTwo a) (normTwo b)]

theorem normTwo_add_le_h4 {u v w : Path k} (hu : SqPath u) (hv : SqPath v) (hw : SqPath w) :
    normTwo (u - w) ≤ normTwo (u - v) + normTwo (v - w) := by
  rw [← sub_add_sub_cancel u v w]
  exact normTwo_add_le_aux (hu.sub hv) (hv.sub hw)

theorem normOne_add_le {u v w : Path k} (hu : IntPath u) (hv : IntPath v) (hw : IntPath w) :
    normOne (u - w) ≤ normOne (u - v) + normOne (v - w) := by
  simp only [normOne]
  rw [← integral_add (intPath_integrable_frob (intPath_sub hu hv))
    (intPath_integrable_frob (intPath_sub hv hw))]
  refine integral_mono (intPath_integrable_frob (intPath_sub hu hw))
    ((intPath_integrable_frob (intPath_sub hu hv)).add
      (intPath_integrable_frob (intPath_sub hv hw))) fun s => ?_
  have hsplit : (u - w) s = (u - v) s + (v - w) s :=
    (sub_add_sub_cancel (u s) (v s) (w s)).symm
  rw [hsplit]
  exact frob_add_le ((u - v) s) ((v - w) s)

theorem normOne_le_normTwo_h4 {u : Path k} (hu : SqPath u) : normOne u ≤ normTwo u := by
  haveI : IsProbabilityMeasure (volume.restrict unitTime) := isProbabilityMeasure_unitTime
  set m : ℝ := normOne u
  have hm_nonneg : 0 ≤ m := integral_nonneg fun s => frob_nonneg (u s)
  have hf_int : Integrable (fun s => frob (u s)) (volume.restrict unitTime) :=
    intPath_integrable_frob (sqPath_int hu)
  have hf2_int : Integrable (fun s => frob (u s) ^ 2) (volume.restrict unitTime) := by
    simpa only [frob_sq] using sqPath_integrable_dotM hu hu
  have h1 : Integrable (fun s => 2 * m * frob (u s)) (volume.restrict unitTime) :=
    hf_int.const_mul (2 * m)
  have h2 : Integrable (fun _ : ℝ => m ^ 2) (volume.restrict unitTime) :=
    integrable_const (m ^ 2)
  have hvar : 0 ≤ ∫ s in unitTime, (frob (u s) - m) ^ 2 :=
    integral_nonneg fun s => sq_nonneg _
  have hexp : (∫ s in unitTime, (frob (u s) - m) ^ 2) = pair u u - m ^ 2 := by
    have hpt : ∀ s, (frob (u s) - m) ^ 2 = frob (u s) ^ 2 - 2 * m * frob (u s) + m ^ 2 :=
      fun s => by ring
    simp_rw [hpt]
    rw [integral_add (integrable_fun_sub hf2_int h1) h2, integral_sub hf2_int h1,
      integral_const_mul, setIntegral_const_unitTime]
    have hpair : (∫ s in unitTime, frob (u s) ^ 2) = pair u u := by
      simp only [frob_sq, pair]
    rw [hpair]
    change pair u u - 2 * m * m + m ^ 2 = pair u u - m ^ 2
    ring
  have hm_sq : m ^ 2 ≤ pair u u := by linarith
  rw [normTwo, ← Real.sqrt_sq hm_nonneg]
  exact Real.sqrt_le_sqrt hm_sq

/-- Pairing with a bounded path. -/
theorem abs_pair_le_normOne {p u : Path k} (hp : SqPath p) (hu : IntPath u) {C : ℝ}
    (hC : ∀ s ∈ unitTime, frob (p s) ≤ C) : |pair p u| ≤ C * normOne u := by
  have hdot_meas : AEStronglyMeasurable (fun s => dotM (p s) (u s)) (volume.restrict unitTime) := by
    simp only [dotM]
    exact aestronglyMeasurable_finset_sum _ fun i _ =>
      aestronglyMeasurable_finset_sum _ fun j _ =>
        (hp i j).aestronglyMeasurable.mul (hu i j).aestronglyMeasurable
  have hC_int : Integrable (fun s => C * frob (u s)) (volume.restrict unitTime) :=
    (intPath_integrable_frob hu).const_mul C
  have hbound_ae : ∀ᵐ s ∂(volume.restrict unitTime), ‖dotM (p s) (u s)‖ ≤ C * frob (u s) :=
    ae_restrict_of_forall_mem measurableSet_Ico fun s hs => by
      rw [Real.norm_eq_abs]
      exact le_trans (abs_dotM_le (p s) (u s))
        (mul_le_mul_of_nonneg_right (hC s hs) (frob_nonneg (u s)))
  have hnorm_int : Integrable (fun s => ‖dotM (p s) (u s)‖) (volume.restrict unitTime) :=
    hC_int.mono' hdot_meas.norm (hbound_ae.mono fun s hs => by rwa [norm_norm])
  calc |pair p u|
      = ‖∫ s in unitTime, dotM (p s) (u s)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in unitTime, ‖dotM (p s) (u s)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in unitTime, C * frob (u s) := integral_mono_ae hnorm_int hC_int hbound_ae
    _ = C * normOne u := integral_const_mul C _

private theorem normTwo_sub_comm (a b : Path k) : normTwo (a - b) = normTwo (b - a) := by
  simp only [normTwo, pair, dotM, Pi.sub_apply, Matrix.sub_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem abs_normTwo_sub_le {a b : Path k} (ha : SqPath a) (hb : SqPath b) :
    |normTwo a - normTwo b| ≤ normTwo (a - b) := by
  have h1 : normTwo a ≤ normTwo (a - b) + normTwo b := by
    have := normTwo_add_le_aux (ha.sub hb) hb
    simpa [sub_add_cancel] using this
  have h2 : normTwo b ≤ normTwo (a - b) + normTwo a := by
    have := normTwo_add_le_aux (hb.sub ha) ha
    rw [sub_add_cancel, normTwo_sub_comm b a] at this
    exact this
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem compressSq_tendsto (W : Mat k) {u : ℕ → Path k} {v : Path k} (hu : ∀ n, SqPath (u n))
    (hv : SqPath v) (h : Tendsto (fun n => normTwo (u n - v)) atTop (𝓝 0)) :
    Tendsto (fun n => compressSq W (u n)) atTop (𝓝 (compressSq W v)) := by
  let c : Path k → Path k := fun d s => W * d s * W
  have hc_sq : ∀ {d : Path k}, SqPath d → SqPath (c d) := fun hd => sqPath_compress W hd
  have hc_eq : ∀ d : Path k, compressSq W d = normTwo (c d) ^ 2 := fun d => by
    rw [normTwo, Real.sq_sqrt (pair_self_nonneg (c d)), pair, compressSq]
  have hlip : ∀ n, |normTwo (c (u n)) - normTwo (c v)| ≤ dotM W W * normTwo (u n - v) := by
    intro n
    refine le_trans (abs_normTwo_sub_le (hc_sq (hu n)) (hc_sq hv)) ?_
    have hsub : c (u n) - c v = c (u n - v) := by
      ext s i j
      change (W * u n s * W - W * v s * W) i j = (W * (u n s - v s) * W) i j
      rw [mul_sub, sub_mul]
    rw [hsub, normTwo, normTwo]
    have hpair_le :
        pair (c (u n - v)) (c (u n - v)) ≤ dotM W W ^ 2 * pair (u n - v) (u n - v) := by
      rw [pair, pair, ← integral_const_mul]
      exact integral_mono
        (sqPath_integrable_dotM (hc_sq ((hu n).sub hv)) (hc_sq ((hu n).sub hv)))
        ((sqPath_integrable_dotM ((hu n).sub hv) ((hu n).sub hv)).const_mul (dotM W W ^ 2))
        fun s => dotM_compress_le W ((u n - v) s)
    calc Real.sqrt (pair (c (u n - v)) (c (u n - v)))
        ≤ Real.sqrt (dotM W W ^ 2 * pair (u n - v) (u n - v)) := Real.sqrt_le_sqrt hpair_le
      _ = Real.sqrt (dotM W W ^ 2) * Real.sqrt (pair (u n - v) (u n - v)) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = dotM W W * Real.sqrt (pair (u n - v) (u n - v)) := by
          rw [Real.sqrt_sq (dotM_nonneg W)]
  have hzero : Tendsto (fun n => dotM W W * normTwo (u n - v)) atTop (𝓝 0) := by
    simpa using h.const_mul (dotM W W)
  have habs : Tendsto (fun n => |normTwo (c (u n)) - normTwo (c v)|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) hlip hzero
  have hnorm : Tendsto (fun n => normTwo (c (u n))) atTop (𝓝 (normTwo (c v))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using habs
  simpa only [hc_eq] using hnorm.pow 2

end SpinGlass
