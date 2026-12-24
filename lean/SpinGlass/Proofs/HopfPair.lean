-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfMatrix

/-! The pairing of square-integrable matrix fields on the time interval. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

instance unitTime_prob : IsProbabilityMeasure (volume.restrict unitTime) :=
  ⟨by simp [unitTime]⟩

theorem unitTime_meas : MeasurableSet unitTime := measurableSet_Ico

theorem L2P.zero : L2P (0 : Path k) := fun _ _ => by simp
theorem L2P.add {p q : Path k} (hp : L2P p) (hq : L2P q) : L2P (p + q) :=
  fun i j => (hp i j).add (hq i j)
theorem L2P.sub {p q : Path k} (hp : L2P p) (hq : L2P q) : L2P (p - q) :=
  fun i j => (hp i j).sub (hq i j)
theorem L2P.smul {p : Path k} (c : ℝ) (hp : L2P p) : L2P (c • p) :=
  fun i j => (hp i j).const_mul c
theorem L2P.congr {p q : Path k} (hp : L2P p) (h : p =ᵐ[volume.restrict unitTime] q) : L2P q :=
  fun i j => (hp i j).ae_eq (h.mono fun s hs => by simp only [hs])
theorem SymL2.l2 {p : Path k} (hp : SymL2 p) : L2P p := hp.2

theorem dotM_integrable {p q : Path k} (hp : L2P p) (hq : L2P q) :
    IntegrableOn (fun s => dotM (p s) (q s)) unitTime := by
  unfold dotM
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hp i j).integrable_mul (hq i j)

theorem pair_comm (p q : Path k) : pair p q = pair q p := by simp only [pair, dotM_comm]
theorem pair_add_left {p p' q : Path k} (hp : L2P p) (hp' : L2P p') (hq : L2P q) :
    pair (p + p') q = pair p q + pair p' q := by
  simp only [pair, Pi.add_apply, dotM_add_left]
  exact integral_add (dotM_integrable hp hq) (dotM_integrable hp' hq)
theorem pair_sub_left {p p' q : Path k} (hp : L2P p) (hp' : L2P p') (hq : L2P q) :
    pair (p - p') q = pair p q - pair p' q := by
  simp only [pair, Pi.sub_apply, dotM_sub_left]
  exact integral_sub (dotM_integrable hp hq) (dotM_integrable hp' hq)
theorem pair_smul_left (c : ℝ) (p q : Path k) : pair (c • p) q = c * pair p q := by
  simp only [pair, Pi.smul_apply, dotM_smul_left]
  exact integral_const_mul c _
theorem pair_add_right {p q q' : Path k} (hp : L2P p) (hq : L2P q) (hq' : L2P q') :
    pair p (q + q') = pair p q + pair p q' := by
  rw [pair_comm, pair_add_left hq hq' hp, pair_comm q, pair_comm q']
theorem pair_sub_right {p q q' : Path k} (hp : L2P p) (hq : L2P q) (hq' : L2P q') :
    pair p (q - q') = pair p q - pair p q' := by
  rw [pair_comm, pair_sub_left hq hq' hp, pair_comm q, pair_comm q']
theorem pair_smul_right (c : ℝ) (p q : Path k) : pair p (c • q) = c * pair p q := by
  rw [pair_comm, pair_smul_left, pair_comm]
@[simp] theorem pair_zero_left (p : Path k) : pair 0 p = 0 := by simp [pair]
@[simp] theorem pair_zero_right (p : Path k) : pair p 0 = 0 := by simp [pair]

theorem pair_congr {p p' q q' : Path k} (h : ∀ s ∈ unitTime, p s = p' s)
    (h' : ∀ s ∈ unitTime, q s = q' s) : pair p q = pair p' q' :=
  setIntegral_congr_fun unitTime_meas fun s hs => by simp only [h s hs, h' s hs]
theorem pair_congr_ae {p p' : Path k} (h : p =ᵐ[volume.restrict unitTime] p') (q : Path k) :
    pair p q = pair p' q :=
  integral_congr_ae (h.mono fun s hs => by simp only [hs])

theorem pair_self_nonneg (p : Path k) : 0 ≤ pair p p :=
  integral_nonneg fun _ => dotM_self_nonneg _
theorem normTwo_nonneg (p : Path k) : 0 ≤ normTwo p := Real.sqrt_nonneg _
theorem normTwo_sq (p : Path k) : normTwo p ^ 2 = pair p p := Real.sq_sqrt (pair_self_nonneg p)
@[simp] theorem normTwo_zero : normTwo (0 : Path k) = 0 := by simp [normTwo]

theorem normTwo_smul (c : ℝ) (p : Path k) : normTwo (c • p) = |c| * normTwo p := by
  rw [normTwo, pair_smul_left, pair_smul_right, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c),
    Real.sqrt_mul_self_eq_abs, normTwo]

theorem normTwo_sub_comm (p q : Path k) : normTwo (p - q) = normTwo (q - p) := by
  have : p - q = (-1 : ℝ) • (q - p) := by simp
  rw [this, normTwo_smul]; simp

/-- The Cauchy-Schwarz inequality. -/
theorem abs_pair_le {p q : Path k} (hp : L2P p) (hq : L2P q) :
    |pair p q| ≤ normTwo p * normTwo q := by
  have h : ∀ x : ℝ, 0 ≤ pair p p * (x * x) + 2 * pair p q * x + pair q q := fun x => by
    have h0 := pair_self_nonneg (x • p + q)
    rw [pair_add_left (hp.smul x) hq ((hp.smul x).add hq),
      pair_add_right (hp.smul x) (hp.smul x) hq, pair_add_right hq (hp.smul x) hq,
      pair_smul_left, pair_smul_right, pair_smul_left, pair_smul_right, pair_comm q p] at h0
    linarith
  have hd := discrim_le_zero h
  rw [discrim] at hd
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (normTwo_nonneg _) (normTwo_nonneg _))
  rw [mul_pow, normTwo_sq, normTwo_sq]
  linarith

theorem normTwo_add_le {p q : Path k} (hp : L2P p) (hq : L2P q) :
    normTwo (p + q) ≤ normTwo p + normTwo q := by
  refine (sq_le_sq₀ (normTwo_nonneg _) (add_nonneg (normTwo_nonneg _) (normTwo_nonneg _))).mp ?_
  rw [normTwo_sq, pair_add_left hp hq (hp.add hq), pair_add_right hp hp hq,
    pair_add_right hq hp hq, pair_comm q p, add_sq, normTwo_sq, normTwo_sq]
  linarith [le_abs_self (pair p q), abs_pair_le hp hq]

theorem frob_integrable {p : Path k} (hp : L2P p) :
    IntegrableOn (fun s => frob (p s)) unitTime := by
  have h := dotM_integrable hp hp
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h)
    (Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (frob_nonneg _), Pi.add_apply, ← frob_sq]
  nlinarith [frob_nonneg (p s), sq_nonneg (frob (p s) - 1)]

/-- The interval has length one, so the first norm is below the second. -/
theorem normOne_le_normTwo {p : Path k} (hp : L2P p) : normOne p ≤ normTwo p := by
  set m := normOne p with hm
  have h1 := frob_integrable hp
  have h2 : IntegrableOn (fun s => frob (p s) ^ 2) unitTime := by
    simpa only [frob_sq] using dotM_integrable hp hp
  have h3 : 0 ≤ ∫ s in unitTime, (frob (p s) - m) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h4 : ∫ s in unitTime, (frob (p s) - m) ^ 2 = pair p p - 2 * m * m + m ^ 2 := by
    have he : ∀ s, (frob (p s) - m) ^ 2 = frob (p s) ^ 2 - 2 * m * frob (p s) + m ^ 2 :=
      fun s => by ring
    simp only [he]
    have e1 : ∫ s in unitTime, (frob (p s) ^ 2 - 2 * m * frob (p s) + m ^ 2)
        = (∫ s in unitTime, (frob (p s) ^ 2 - 2 * m * frob (p s))) + ∫ s in unitTime, m ^ 2 :=
      integral_add (h2.sub (h1.const_mul _)) (integrable_const _)
    have e2 : ∫ s in unitTime, (frob (p s) ^ 2 - 2 * m * frob (p s))
        = (∫ s in unitTime, frob (p s) ^ 2) - ∫ s in unitTime, 2 * m * frob (p s) :=
      integral_sub h2 (h1.const_mul _)
    rw [e1, e2, integral_const_mul]
    simp only [frob_sq, integral_const, probReal_univ, one_smul]
    rfl
  rw [h4] at h3
  refine Real.le_sqrt_of_sq_le ?_
  linarith

/-- Passage to the limit in the pairing for bounded almost everywhere convergence. -/
theorem tendsto_pair_of_ae {p : ℕ → Path k} {p' q : Path k} {B : ℝ} (hp : ∀ n, L2P (p n))
    (hB : ∀ n, ∀ s ∈ unitTime, frob (p n s) ≤ B) (hq : L2P q)
    (h : ∀ᵐ s ∂volume.restrict unitTime, Tendsto (fun n => p n s) atTop (𝓝 (p' s))) :
    Tendsto (fun n => pair (p n) q) atTop (𝓝 (pair p' q)) := by
  refine tendsto_integral_of_dominated_convergence (fun s => B * frob (q s))
    (fun n => (dotM_integrable (hp n) hq).aestronglyMeasurable)
    ((frob_integrable hq).const_mul B) (fun n => ?_) (h.mono fun s hs => ?_)
  · filter_upwards [ae_restrict_mem unitTime_meas] with s hs
    exact (abs_dotM_le _ _).trans (mul_le_mul_of_nonneg_right (hB n s hs) (frob_nonneg _))
  · exact ((dotM_left_continuous (q s)).tendsto (p' s)).comp hs

end SpinGlass
