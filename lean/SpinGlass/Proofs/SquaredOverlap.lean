-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.SignRecovery
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace SpinGlass

namespace SquaredOverlap

def square (r : Arr) : Arr := fun i j => (r i j)^2

def squareLaw (μ : Measure ℝ) : Measure ℝ := μ.map (fun x => x^2)

def Gram (r : Arr) : Prop :=
  (∀ i j, r i j = r j i) ∧ (∀ i, r i i = 1) ∧
    ∀ (k : ℕ) (v : Fin k → ℝ), 0 ≤ ∑ i, ∑ j, v i * v j * r i.val j.val

def Exchangeable (ν : Measure Arr) : Prop :=
  ∀ e : Equiv.Perm ℕ, ν.map (fun r i j => r (e i) (e j)) = ν

/-- Only the upper off-diagonal coordinates are retained. -/
def off (r : Arr) : Arr := fun i j => if i < j then r i j else 0

def fullIdentity (μ : Measure ℝ) (ν : Measure Arr) : Prop :=
  ∀ (l : ℕ), 2 ≤ l → ∀ (F : Block l → ℝ) (f : ℝ → ℝ),
    boundedBorel F → boundedBorel f →
    (l : ℝ) * (∫ r, F (crop l r) * f (r 0 l) ∂ν) =
      (∫ r, F (crop l r) ∂ν) * (∫ x, f x ∂μ) +
      ∑ i ∈ Finset.range (l-1), ∫ r, F (crop l r) * f (r 0 (i+1)) ∂ν

/-- Premises for reconstruction of a nonnegative off-diagonal law.
The constant diagonal is normalized to one. -/
structure Admissible (μ : Measure ℝ) (ν : Measure Arr) : Prop where
  prob : IsProbabilityMeasure ν
  unit : μ (Icc 0 1) = 1
  gram : ∀ᵐ r ∂ν, Gram r
  exch : Exchangeable ν
  marginal : ν.map (fun r => r 0 1) = μ
  identity : fullIdentity μ ν

/-- The uniqueness consequence of Aronow–Lopatto, Proposition 7.1.
The input concerns only the off-diagonal law, on the squared scale. -/
def OffDiagonalUniqueness (μ : Measure ℝ) : Prop :=
  ∀ ν τ, Admissible μ ν → Admissible μ τ → ν.map off = τ.map off

private theorem gram_measurable : MeasurableSet {r | Gram r} := by
  apply IsClosed.measurableSet
  simp only [Gram, ofPred_and, ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun k => isClosed_iInter fun v =>
      isClosed_le continuous_const (by fun_prop)

private theorem quad_form {k : ℕ} (r : Arr) (v : Fin k → ℝ) :
    dotProduct (star v) ((Matrix.of fun i j : Fin k => r i.val j.val).mulVec v) =
      ∑ i, ∑ j, v i * v j * r i.val j.val := by
  simp only [Matrix.mulVec, dotProduct, star_trivial, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Schur multiplication applies to each principal block, so we never
need positivity of the matrix formed by taking absolute values. -/
theorem square_gram {r : Arr} (hr : Gram r) : Gram (square r) := by
  refine ⟨fun i j => by simp only [square,hr.1 i j], fun i => by simp [square,hr.2.1], ?_⟩
  intro k v
  let A := Matrix.of fun i j : Fin k => r i.val j.val
  have hA : A.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j => hr.1 _ _)
    · intro w
      rw [quad_form r w]
      exact hr.2.2 k w
  have hsq : (Matrix.of fun i j : Fin k => square r i.val j.val) = Matrix.hadamard A A := by
    ext i j
    simp [A,square,pow_two]
  rw [← quad_form, hsq]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hA.hadamard hA)).2 v

private theorem measurable_square : Measurable square := by unfold square; fun_prop

theorem squared_gram_law {ν : Measure Arr} (hν : ∀ᵐ r ∂ν, Gram r) :
    ∀ᵐ r ∂ν.map square, Gram r :=
  (ae_map_iff measurable_square.aemeasurable gram_measurable).mpr
    (hν.mono fun _ hr => square_gram hr)

private theorem squared_exchange {ν : Measure Arr} (hν : Exchangeable ν) :
    Exchangeable (ν.map square) := by
  intro e
  let σ := fun (r : Arr) (i j : ℕ) => r (e i) (e j)
  have hm : Measurable σ := by unfold σ; fun_prop
  change (ν.map square).map σ = ν.map square
  calc
    _ = ν.map (σ ∘ square) := Measure.map_map hm measurable_square
    _ = (ν.map σ).map square := (Measure.map_map measurable_square hm).symm
    _ = _ := by rw [show ν.map σ = ν from hν e]

private theorem squared_marginal {μ : Measure ℝ} {ν : Measure Arr} (ha : absoluteLaw ν = μ) :
    (ν.map square).map (fun r => r 0 1) = squareLaw μ := by
  rw [← ha, absoluteLaw, squareLaw,
    Measure.map_map (by fun_prop) measurable_square,
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (Measure.map · ν) ?_
  funext r
  simp [square]

private theorem squared_unit {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : μ (Icc 0 1) = 1) :
    squareLaw μ (Icc 0 1) = 1 := by
  rw [squareLaw, Measure.map_apply (by fun_prop) measurableSet_Icc]
  apply le_antisymm prob_le_one
  rw [← h]
  exact measure_mono fun x hx => ⟨sq_nonneg x,pow_le_one₀ hx.1 hx.2⟩


private def squareBlock {l : ℕ} (b : Block l) : Block l := fun i j => (b i j)^2

private theorem crop_square (l : ℕ) (r : Arr) :
    crop l (square r) = squareBlock (crop l r) := by
  funext i j
  by_cases h : i < j <;> simp [crop,square,squareBlock,h]

private theorem crop_measurable (l : ℕ) : Measurable (crop l) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  by_cases h : i < j
  · simp only [crop,ite_eq_left h]
    fun_prop
  · simp only [crop,ite_eq_right h]
    exact measurable_const

/-- Precompose both bounded tests with squaring. The given identity
conditions on the earlier signed overlaps, so these tests are allowed. -/
theorem squared_identity {μ : Measure ℝ} {ν : Measure Arr} (hg : GG μ ν) :
    fullIdentity (squareLaw μ) (ν.map square) := by
  intro l hl F f hF hf
  have hm : Measurable (@squareBlock l) := by unfold squareBlock; fun_prop
  have hsq : Measurable (fun x : ℝ => x^2) := by fun_prop
  have hb : boundedBorel (F ∘ squareBlock) := by
    obtain ⟨B,hB⟩ := hF.2
    exact ⟨hF.1.comp hm, B, fun _ => hB _⟩
  have hc : boundedBorel (fun x => f (x^2)) := by
    obtain ⟨B,hB⟩ := hf.2
    exact ⟨hf.1.comp hsq,B,fun _ => hB _⟩
  have htest := hF.1.comp (crop_measurable l)
  have he (j : ℕ) : (∫ r, F (crop l r) * f (r 0 j) ∂ν.map square) =
      ∫ r, (F ∘ squareBlock) (crop l r) * f (|r 0 j|^2) ∂ν := by
    have hmj : Measurable (fun r : Arr => f (r 0 j)) := hf.1.comp (by fun_prop)
    rw [integral_map_of_stronglyMeasurable measurable_square
      (f := fun r => F (crop l r) * f (r 0 j)) (htest.mul hmj).stronglyMeasurable]
    simp only [crop_square,Function.comp_apply,sq_abs]
    rfl
  have hmean : (∫ r, F (crop l r) ∂ν.map square) =
      ∫ r, (F ∘ squareBlock) (crop l r) ∂ν := by
    rw [integral_map_of_stronglyMeasurable measurable_square
      (f := fun r => F (crop l r)) htest.stronglyMeasurable]
    simp only [crop_square,Function.comp_apply]
  rw [he l,hmean,squareLaw,integral_map_of_stronglyMeasurable hsq hf.1.stronglyMeasurable]
  simp_rw [he]
  exact hg l hl _ _ hb hc

theorem squared_admissible {μ : Measure ℝ} {ν : Measure Arr}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hunit : μ (Icc 0 1) = 1)
    (hgram : ∀ᵐ r ∂ν, Gram r) (he : Exchangeable ν) (ha : absoluteLaw ν = μ)
    (hg : GG μ ν) : Admissible (squareLaw μ) (ν.map square) :=
  ⟨(Measure.isProbabilityMeasure_map_iff measurable_square.aemeasurable).mpr inferInstance,
    squared_unit hunit,squared_gram_law hgram,squared_exchange he,squared_marginal ha,
    squared_identity hg⟩

def recover (r : Arr) : Arr := fun i j =>
  if i = j then 1 else Real.sqrt (r (min i j) (max i j))

private theorem recover_off {r : Arr} (hr : Gram r) :
    recover (off (square r)) = SignRecovery.magnitude r := by
  funext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [recover,off,square,SignRecovery.magnitude,h.ne,h,
      min_eq_left h.le,max_eq_right h.le,Real.sqrt_sq_eq_abs]
  · subst j
    simp [recover,SignRecovery.magnitude,hr.2.1]
  · simp [recover,off,square,SignRecovery.magnitude,h.ne',h,
      min_eq_right h.le,max_eq_left h.le,Real.sqrt_sq_eq_abs,hr.1 j i]

/-- This completion is only applied to arrays known to be symmetric
with unit diagonal. Off-diagonal uniqueness alone says nothing about it. -/
theorem recover_law {ν : Measure Arr} (h : ∀ᵐ r ∂ν, Gram r) :
    ((ν.map square).map off).map recover = ν.map SignRecovery.magnitude := by
  have h1 : Measurable off := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    by_cases h : i < j
    · simp only [off,ite_eq_left h]
      fun_prop
    · simp only [off,ite_eq_right h]
      exact measurable_const
  have h2 : Measurable recover := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    by_cases h : i = j
    · simp only [recover,ite_eq_left h]
      exact measurable_const
    · simp only [recover,ite_eq_right h]
      fun_prop
  rw [Measure.map_map h2 h1,Measure.map_map (h2.comp h1) measurable_square]
  exact Measure.map_congr (h.mono fun _ hr => recover_off hr)

end SquaredOverlap

open SquaredOverlap

/-- Apply the off-diagonal uniqueness input to both squared arrays at
the same marginal. The target cascade's Gram completion and overlap
identities are explicit hypotheses. -/
theorem absolute_of_squared (C : Cascade)
    (hu : OffDiagonalUniqueness (squareLaw C.μ))
    (hU : ∀ᵐ r ∂C.U, Gram r) (hgU : GG C.μ C.U) :
    AbsoluteReconstruction C := by
  intro ν h ha _ hg
  have : IsProbabilityMeasure C.μ := C.prob
  have : IsProbabilityMeasure C.U := C.cascadeProb
  have : IsProbabilityMeasure ν := h.prob
  have left := squared_admissible C.onUnit h.gram h.exch ha hg
  have hm : C.U.map SignRecovery.magnitude = C.U := by
    conv_rhs => rw [← Measure.map_id (μ := C.U)]
    refine Measure.map_congr ?_
    filter_upwards [C.nonnegative] with r hr
    exact funext fun i => funext fun j => abs_of_nonneg (hr i j).1
  have habs : absoluteLaw C.U = C.μ := by
    refine Eq.trans ?_ C.marginal
    exact Measure.map_congr (C.nonnegative.mono fun _ hr => abs_of_nonneg (hr 0 1).1)
  have right := squared_admissible C.onUnit hU C.exchangeable habs hgU
  have he := congrArg (Measure.map recover) (hu _ _ left right)
  rw [recover_law h.gram, recover_law hU, hm] at he
  exact he

theorem reconstruction_of_squared (C : Cascade)
    (hu : OffDiagonalUniqueness (squareLaw C.μ))
    (hU : ∀ᵐ r ∂C.U, Gram r) (hgU : GG C.μ C.U) :
    Reconstruction C :=
  reconstruction_of_absolute C (absolute_of_squared C hu hU hgU)

end SpinGlass
