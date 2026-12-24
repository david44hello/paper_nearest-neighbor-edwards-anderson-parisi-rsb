-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapDefs
public import SpinGlass.Proofs.HopfCone

/-! Moments of the two laws, and their terminal functions at field zero. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

variable {v : ℝ}

private theorem coin_sum {M : Type*} [AddCommMonoid M] (F : Vec 1 → M) :
    ∑ s ∈ coin.supp, F s = F (WithLp.toLp 2 fun _ => 1) + F (WithLp.toLp 2 fun _ => -1) := by
  have hinj : Function.Injective fun b : Bool => (WithLp.toLp 2 fun _ => signVal b : Vec 1) := by
    intro b d h
    have := congrFun (congrArg WithLp.ofLp h) 0
    revert this
    cases b <;> cases d <;> simp [signVal] <;> norm_num
  rw [coin, Finset.sum_image hinj.injOn, Fintype.sum_bool]
  simp [signVal]

private theorem inner_one (s x : Vec 1) : inner ℝ s x = s 0 * x 0 := by
  simp [PiLp.inner_apply, mul_comm]

private theorem inner_two (s x : Vec 2) : inner ℝ s x = s 0 * x 0 + s 1 * x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem coin_radius : coin.radius = 1 := by
  have h : ∀ s ∈ coin.supp, ‖s‖ = 1 := fun s hs => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hs
    rw [EuclideanSpace.norm_eq]
    cases b <;> simp [signVal]
  obtain ⟨s, hs⟩ := coin.nonempty
  refine le_antisymm (Finset.sup'_le _ _ fun s hs => (h s hs).le) ?_
  rw [← h s hs]
  exact Finset.le_sup' (fun s => ‖s‖) hs
theorem coin_second : coin.second = 1 := by
  rw [FiniteLaw.second, coin_sum]
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [coin, outer]
  norm_num
theorem coin_terminal (x : Vec 1) : coin.terminal 0 x = lcosh (x 0) := by
  rw [FiniteLaw.terminal, coin_sum, lcosh, Real.cosh_eq]
  simp only [inner_one, Pi.zero_apply, zero_add]
  congr 1
  simp
  ring
theorem coin_spinMean (x : Vec 1) :
    coin.spinMean 0 x = WithLp.toLp 2 fun _ => Real.tanh (x 0) := by
  rw [FiniteLaw.spinMean, coin_sum, coin_sum]
  simp only [inner_one, Pi.zero_apply, zero_add]
  ext i
  rw [Subsingleton.elim i 0, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h : Real.exp (x 0) + Real.exp (-x 0) ≠ 0 := by positivity
  simp
  field_simp
  ring

private theorem corner_apply (b : Bool × Bool) :
    corner b 0 = signVal b.1 ∧ corner b 1 = signVal b.2 := ⟨rfl, rfl⟩

private theorem mem_supp {v : ℝ} {s : Vec 2} (hs : s ∈ (pairLaw v).supp) : ∃ b, s = corner b := by
  classical
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
  exact ⟨b, rfl⟩

/-- Sums over the support as sums over all four corners. -/
theorem pairLaw_sum {M : Type*} [AddCommMonoid M] [Module ℝ M] (v : ℝ) (F : Vec 2 → M) :
    ∑ s ∈ (pairLaw v).supp, (pairLaw v).weight s • F s =
      ∑ b, pairWeight v (corner b) • F (corner b) := by
  classical
  change ∑ s ∈ (Finset.univ.image corner).filter (fun s => 0 < pairWeight v s),
    pairWeight v s • F s = _
  rw [Finset.sum_filter_of_ne, Finset.sum_image corner_inj.injOn]
  intro s hs h
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hs
  exact lt_of_le_of_ne (pairWeight_nonneg v b) fun h0 => h (by rw [← h0, zero_smul])

theorem pairLaw_supp (v : ℝ) : ∀ s ∈ (pairLaw v).supp, s ∈ spinPairs := fun s hs a => by
  obtain ⟨⟨b, d⟩, rfl⟩ := mem_supp hs
  fin_cases a <;> cases b <;> cases d <;> simp [corner, signVal]
/-- Inside the interval all four points have positive weight. -/
theorem pairLaw_full (hv : |v| < 1) : (pairLaw v).supp = Finset.univ.image corner := by
  classical
  refine Finset.filter_true_of_mem fun s hs => ?_
  obtain ⟨⟨b, d⟩, -, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨h1, h2⟩ := abs_lt.mp hv
  rw [pairWeight, clip_eq hv.le]
  cases b <;> cases d <;> simp [corner, signVal] <;> linarith
theorem pairLaw_radius (v : ℝ) : (pairLaw v).radius = Real.sqrt 2 := by
  have h : ∀ s ∈ (pairLaw v).supp, ‖s‖ = Real.sqrt 2 := fun s hs => by
    obtain ⟨⟨b, d⟩, rfl⟩ := mem_supp hs
    rw [EuclideanSpace.norm_eq]
    congr 1
    cases b <;> cases d <;> simp [Fin.sum_univ_two, corner, signVal] <;> norm_num
  obtain ⟨s, hs⟩ := (pairLaw v).nonempty
  refine le_antisymm (Finset.sup'_le _ _ fun s hs => (h s hs).le) ?_
  rw [← h s hs]
  exact Finset.le_sup' (fun s => ‖s‖) hs
theorem pairLaw_second (hv : |v| ≤ 1) : (pairLaw v).second = sym2 1 v := by
  rw [FiniteLaw.second, pairLaw_sum v fun s => outer s s, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pairWeight, clip_eq hv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [outer, corner, signVal, sym2] <;> ring
theorem pairLaw_cov (hv : |v| ≤ 1) : (pairLaw v).cov = sym2 1 v := by
  have h : (pairLaw v).centroid = 0 := by
    rw [FiniteLaw.centroid, pairLaw_sum v fun s => s, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, pairWeight, clip_eq hv]
    ext i
    fin_cases i <;> simp [corner, signVal] <;> ring
  rw [FiniteLaw.cov, pairLaw_second hv, h]
  ext i j
  simp [outer]
theorem pairLaw_terminal (hv : |v| < 1) : (pairLaw v).terminal 0 = twoL := by
  classical
  funext x
  rw [FiniteLaw.terminal, pairLaw_full hv, Finset.sum_image corner_inj.injOn,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, inner_two, corner_apply, Pi.zero_apply, zero_add]
  rw [twoL, lcosh, lcosh, ← Real.log_mul (by have := Real.cosh_pos (x 0); positivity)
    (by have := Real.cosh_pos (x 1); positivity), Real.cosh_eq, Real.cosh_eq]
  congr 1
  simp [signVal, Real.exp_add]
  ring
theorem pairLaw_spinMean (hv : |v| < 1) : (pairLaw v).spinMean 0 = twoT := by
  classical
  funext x
  rw [FiniteLaw.spinMean, pairLaw_full hv, Finset.sum_image corner_inj.injOn,
    Finset.sum_image corner_inj.injOn, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, inner_two, corner_apply, Pi.zero_apply, zero_add]
  have h0 : Real.exp (x 0) + Real.exp (-x 0) ≠ 0 := by positivity
  have h1 : Real.exp (x 1) + Real.exp (-x 1) ≠ 0 := by positivity
  have h2 : Real.exp (signVal true * x 0 + signVal true * x 1) +
      Real.exp (signVal true * x 0 + signVal false * x 1) +
      (Real.exp (signVal false * x 0 + signVal true * x 1) +
        Real.exp (signVal false * x 0 + signVal false * x 1)) =
      (Real.exp (x 0) + Real.exp (-x 0)) * (Real.exp (x 1) + Real.exp (-x 1)) := by
    simp [signVal, Real.exp_add]; ring
  rw [h2]
  ext i
  fin_cases i
  · simp only [twoT, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    simp [corner, signVal, Real.exp_add]
    field_simp
    ring
  · simp only [twoT, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    simp [corner, signVal, Real.exp_add]
    field_simp
    ring
/-- The conditional probabilities of the four spin values at field zero. -/
theorem pairLaw_prob (hv : |v| < 1) {s : Vec 2} (hs : s ∈ (pairLaw v).supp) (x : Vec 2) :
    Real.exp ((0 : Vec 2 → ℝ) s + inner ℝ s x - (pairLaw v).terminal 0 x) =
      (1 + s 0 * Real.tanh (x 0)) * (1 + s 1 * Real.tanh (x 1)) / 4 := by
  have hc0 := Real.cosh_pos (x 0)
  have hc1 := Real.cosh_pos (x 1)
  have h1 : Real.exp (twoL x) = 2 * Real.cosh (x 0) * (2 * Real.cosh (x 1)) := by
    rw [twoL, Real.exp_add, lcosh, lcosh, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  have key : ∀ e y : ℝ, e = 1 ∨ e = -1 → Real.exp (e * y) = Real.cosh y * (1 + e * Real.tanh y) :=
    fun e y he => by
      have hc := (Real.cosh_pos y).ne'
      rw [Real.tanh_eq_sinh_div_cosh]
      rcases he with rfl | rfl
      · rw [one_mul, ← Real.cosh_add_sinh]; field_simp
      · rw [neg_one_mul, ← Real.cosh_sub_sinh]; field_simp; ring
  have hs2 := pairLaw_supp v s hs
  rw [pairLaw_terminal hv, Pi.zero_apply, zero_add, inner_two, Real.exp_sub, h1, Real.exp_add,
    key _ _ (hs2 0), key _ _ (hs2 1)]
  field_simp
  ring

end SpinGlass.Gap
