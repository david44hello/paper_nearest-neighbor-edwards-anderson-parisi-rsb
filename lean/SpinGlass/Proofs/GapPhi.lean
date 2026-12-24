-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapPair
public import SpinGlass.Proofs.GapWeak
public import SpinGlass.Proofs.GapGridSol
public import SpinGlass.Proofs.GapQuant
public import SpinGlass.Proofs.GapOrder
public import SpinGlass.Proofs.ExtDense


/-! The Parisi functional through the functional of Theorem 2.1 for one spin. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

variable {ψ : Path 1 → ℝ} {p : Path 1 → Path 1}

/-- The value of a recursion with weakly increasing exponents. -/
theorem weak_value (hc : Convex coin ψ p) {U : Levels} (hU : Weak 0 0 U) :
    Q2 (onePath fun s => levelAt 0 U s / 2) ∧
      val 0 U 0 = top 0 U / 2 - ψ (onePath fun s => levelAt 0 U s / 2) := by
  obtain ⟨l, hl, h0, hval, hlev⟩ := compress le_rfl hU
  have hl' : Ok (-1) 0 l := hl.weaken (by norm_num)
  have hv := oneGrid_valid hl' h0
  have he : (onePath fun s => levelAt 0 U s / 2) = (oneGrid l).path := by
    rw [oneGrid_path]
    refine indicator_congr fun s hs => ?_
    simp only [hlev s hs.2]
  rw [he, hc.step _ hv, (one_level hl' h0).2.1, hval 0]
  exact ⟨Grid.path_Q2 hv, by ring⟩

theorem onePath_Q2 {a : ℝ → ℝ} (ha : IsQuant a) {κ : ℝ} (hκ : 0 ≤ κ) :
    Q2 (onePath fun s => κ * a s) := by
  refine (box_qinf (D := κ • (1 : Mat 1)) (onePath_ordered ha hκ) fun s hs => ?_).q2
  have h : κ • (1 : Mat 1) - onePath (fun s => κ * a s) s = (κ * (1 - a s)) • (1 : Mat 1) := by
    rw [onePath, indicator_of_mem hs]; module
  rw [h]
  exact Matrix.PosSemidef.one.smul (mul_nonneg hκ (by linarith [(ha.mem s hs).2]))

/-- The functional is monotone, since slopes are in the cone. -/
theorem value_mono (hc : Convex coin ψ p) {f g : ℝ → ℝ} (hf : Q2 (onePath f))
    (hg : Q2 (onePath g)) (h : ∀ s ∈ unitTime, f s ≤ g s) : ψ (onePath f) ≤ ψ (onePath g) := by
  have h1 := hc.support _ _ hf hg
  have h2 : 0 ≤ pair (p (onePath f)) (onePath g - onePath f) := by
    refine setIntegral_nonneg unitTime_meas fun s hs => dotM_nonneg ((hc.slope _ hf).1.psd s) ?_
    have : (onePath g - onePath f) s = (g s - f s) • (1 : Mat 1) := by
      rw [Pi.sub_apply, onePath, onePath, indicator_of_mem hs, indicator_of_mem hs]; module
    rw [this]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (h s hs))
  linarith

theorem frob_one (x : ℝ) : frob (x • (1 : Mat 1)) = |x| := by
  rw [frob, ← Real.sqrt_mul_self_eq_abs]
  congr 1
  simp [dotM]

theorem value_close (hc : Convex coin ψ p) {f g : ℝ → ℝ} (hf : Q2 (onePath f))
    (hg : Q2 (onePath g)) {ε : ℝ} (h : ∀ s ∈ unitTime, |g s - f s| ≤ ε) :
    |ψ (onePath g) - ψ (onePath f)| ≤ ε := by
  have h1 := hc.lip _ _ hf.1 hg.1
  rw [coin_radius, one_pow, one_mul] at h1
  refine h1.trans ?_
  have h2 : ∀ s ∈ unitTime, ‖frob ((onePath g - onePath f) s)‖ ≤ ε := fun s hs => by
    have : (onePath g - onePath f) s = (g s - f s) • (1 : Mat 1) := by
      rw [Pi.sub_apply, onePath, onePath, indicator_of_mem hs, indicator_of_mem hs]; module
    rw [this, frob_one, Real.norm_eq_abs, abs_abs]
    exact h s hs
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := unitTime)
    (by simp [unitTime]) h2
  have h4 : (volume : Measure ℝ).real unitTime = 1 := by simp [unitTime, Measure.real]
  rw [h4, mul_one] at h3
  exact (le_abs_self _).trans h3

theorem Phi_eq (hc : Convex coin ψ p) (β : ℝ) (ν : ProbabilityMeasure Level) :
    Phi β ν 0 0 = β ^ 2 / 2 - ψ (onePath fun s => β ^ 2 / 2 * quant ν s) := by
  have hq := onePath_Q2 (quant_isQuant ν) (κ := β ^ 2 / 2) (by positivity)
  have key : ∀ n : ℕ,
      stepSolution β ν ((1 - 0) / 2 ^ n) (2 ^ n) 0 0 ≤
        β ^ 2 / 2 - ψ (onePath fun s => β ^ 2 / 2 * quant ν s) ∧
      β ^ 2 / 2 - ψ (onePath fun s => β ^ 2 / 2 * quant ν s) - β ^ 2 / 2 * (1 / 2) ^ n ≤
        stepSolution β ν ((1 - 0) / 2 ^ n) (2 ^ n) 0 0 := fun n => by
    obtain ⟨U, hU, htop, hsol, hlev⟩ := grid_solution β ν n
    obtain ⟨hU2, hval⟩ := weak_value hc hU
    rw [hsol, hval, htop]
    have h1 := value_mono hc hq hU2 fun s hs => by linarith [(hlev s hs).1]
    have h2 := value_close hc hq hU2 (ε := β ^ 2 / 2 * (1 / 2) ^ n) fun s hs => by
      rw [abs_le]
      have hp : 0 ≤ β ^ 2 / 2 * (1 / 2 : ℝ) ^ n := by positivity
      constructor <;> linarith [(hlev s hs).1, (hlev s hs).2]
    rw [abs_le] at h2
    constructor <;> linarith [h2.2]
  have hb : BddAbove (range fun n : ℕ => stepSolution β ν ((1 - 0) / 2 ^ n) (2 ^ n) 0 0) :=
    ⟨_, by rintro _ ⟨n, rfl⟩; exact (key n).1⟩
  refine le_antisymm (ciSup_le fun n => (key n).1) ?_
  have hlim : Tendsto (fun n : ℕ => β ^ 2 / 2 - ψ (onePath fun s => β ^ 2 / 2 * quant ν s) -
      β ^ 2 / 2 * (1 / 2) ^ n) atTop
      (𝓝 (β ^ 2 / 2 - ψ (onePath fun s => β ^ 2 / 2 * quant ν s) - β ^ 2 / 2 * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_sub _
  rw [mul_zero, sub_zero] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall fun n => (key n).2.trans (le_ciSup hb n))

theorem parisi_quant (hc : Convex coin ψ p) (β : ℝ) (ν : ProbabilityMeasure Level) :
    parisi β ν = β ^ 2 / 4 * (1 + sqInt (quant ν)) -
      ψ (onePath fun s => β ^ 2 / 2 * quant ν s) := by
  rw [parisi, Phi_eq hc, quant_integral]
  ring

end SpinGlass.Gap
