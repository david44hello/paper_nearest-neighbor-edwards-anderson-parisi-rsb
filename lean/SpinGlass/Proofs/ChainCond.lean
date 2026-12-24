-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.Chain

/-! Conditional expectations on coordinate prefixes. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Chain
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)
variable {b b' : Fn ι σ} {i j : ℕ}

private def spliceMat (i : ℕ) : (ι ⊕ ι) → ι → ℝ
  | Sum.inl β, α => if α = β ∧ X.lev α ≤ i then 1 else 0
  | Sum.inr β, α => if α = β ∧ ¬ X.lev α ≤ i then 1 else 0

private lemma affine_spliceMat (i : ℕ) (y z : ι → ℝ) :
    affine (X.spliceMat i) 0 (Sum.elim y z) = X.splice i y z := by
  funext α
  simp only [affine, Pi.zero_apply, zero_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    spliceMat, splice]
  by_cases hα : X.lev α ≤ i <;> simp [hα, ite_mul]

private lemma tame_splice_right {f : (ι → ℝ) → ℝ} (hf : Tame f) (i : ℕ) (y : ι → ℝ) :
    Tame (fun z => f (X.splice i y z)) := by
  let A : ι → ι → ℝ := fun β α => if X.lev α ≤ i then 0 else if α = β then 1 else 0
  let c : ι → ℝ := fun α => if X.lev α ≤ i then y α else 0
  have h : (fun z => f (X.splice i y z)) = fun z => f (affine A c z) := by
    funext z
    congr 1
    funext α
    by_cases hα : X.lev α ≤ i
    · simp [splice, affine, A, c, hα]
    · simp [splice, affine, A, c, hα, ite_mul]
  rw [h]
  exact Tame.comp_affine hf A c

theorem mild_J (s : σ) : Mild ∅ (X.J s) := by
  have hJ : X.J s = fun y => (X.base s + ∑ α, X.slope s α * y α) +
      (-1 : ℝ) * ∑ i ∈ Finset.range X.L, ((X.a i)⁻¹ - (X.a (i + 1))⁻¹) * X.g i y := by
    funext y
    rw [X.J_eq]
    ring
  rw [hJ]
  exact ((mild_const (X.base s)).add
    (Mild.sum Finset.univ fun α _ => (mild_coord α).const_mul (X.slope s α))).add
    ((Mild.sum (Finset.range X.L) fun i hi =>
      (X.mild i (Finset.mem_range.mp hi)).const_mul ((X.a i)⁻¹ - (X.a (i + 1))⁻¹)).const_mul (-1))

theorem tame_p (α : ι) : TameS (X.p α) := fun s =>
  Reg.mono (by simp) ((X.mild_J s).2 α)

theorem integrable_E (hb : TameS b) (s : σ) :
    Integrable (fun y => Real.exp (X.J s y) * b s y) (stdG ι) :=
  Tame.integrable (Reg.mul (X.mild_J s).exp_tame (hb s))

theorem cond_tame (hi : i < X.L) (hb : TameS b) : Tame (X.cond i b) := by
  have hg : Mild ∅ (fun y => -X.g i y) := by
    have h : (fun y => -X.g i y) = fun y => (-1 : ℝ) * X.g i y := by funext y; ring
    rw [h]
    exact (X.mild i hi).const_mul (-1)
  have hint : ∀ s : σ,
      Tame (fun y => ∫ z, Real.exp (X.J s (X.splice i y z)) * b s (X.splice i y z) ∂stdG ι) := by
    intro s
    let F : (ι ⊕ ι → ℝ) → ℝ := fun w =>
      Real.exp (X.J s (affine (X.spliceMat i) 0 w)) * b s (affine (X.spliceMat i) 0 w)
    have hF : Tame F :=
      Tame.comp_affine (Reg.mul (X.mild_J s).exp_tame (hb s)) (X.spliceMat i) 0
    have hF' : Reg ((Finset.univ : Finset ι).disjSum Finset.univ) F :=
      Reg.mono (by intro x _; cases x <;> simp) hF
    have heq :
        (fun y => ∫ z, Real.exp (X.J s (X.splice i y z)) * b s (X.splice i y z) ∂stdG ι) =
        fun y => ∫ z, F (Sum.elim y z) ∂stdG ι := by
      funext y
      simp only [F, X.affine_spliceMat]
    rw [heq]
    exact (reg_integral hF').1
  show Tame (fun y => Real.exp (-X.g i y) *
    ∑ s, ∫ z, Real.exp (X.J s (X.splice i y z)) * b s (X.splice i y z) ∂stdG ι)
  exact Reg.mul hg.exp_tame (Reg.sum Finset.univ fun s _ => hint s)

theorem cond_prefix (hi : i < X.L) (b : Fn ι σ) (y z : ι → ℝ)
    (h : ∀ α, X.lev α ≤ i → y α = z α) : X.cond i b y = X.cond i b z := by
  have hg : X.g i y = X.g i z := X.prefix_only i hi y z h
  have hsp : ∀ w, X.splice i y w = X.splice i z w := by
    intro w
    funext α
    by_cases hα : X.lev α ≤ i
    · simp [splice, hα, h α hα]
    · simp [splice, hα]
  simp only [cond, hg, hsp]

theorem cond_add (hb : TameS b) (hb' : TameS b') (y : ι → ℝ) :
    X.cond i (fun s y => b s y + b' s y) y = X.cond i b y + X.cond i b' y := by
  have hterm : ∀ s : σ,
      ∫ z, Real.exp (X.J s (X.splice i y z)) *
          (b s (X.splice i y z) + b' s (X.splice i y z)) ∂stdG ι =
        (∫ z, Real.exp (X.J s (X.splice i y z)) * b s (X.splice i y z) ∂stdG ι) +
        ∫ z, Real.exp (X.J s (X.splice i y z)) * b' s (X.splice i y z) ∂stdG ι := by
    intro s
    have hi1 : Integrable (fun z => Real.exp (X.J s (X.splice i y z)) *
        b s (X.splice i y z)) (stdG ι) :=
      Tame.integrable (X.tame_splice_right (Reg.mul (X.mild_J s).exp_tame (hb s)) i y)
    have hi2 : Integrable (fun z => Real.exp (X.J s (X.splice i y z)) *
        b' s (X.splice i y z)) (stdG ι) :=
      Tame.integrable (X.tame_splice_right (Reg.mul (X.mild_J s).exp_tame (hb' s)) i y)
    simp_rw [mul_add]
    exact integral_add hi1 hi2
  simp only [cond]
  simp only [hterm, Finset.sum_add_distrib]
  ring

/-- A factor that depends on the prefix only goes outside. -/
theorem cond_pull (h : (ι → ℝ) → ℝ)
    (hh : ∀ y z, (∀ α, X.lev α ≤ i → y α = z α) → h y = h z) (b : Fn ι σ) (y : ι → ℝ) :
    X.cond i (fun s y => h y * b s y) y = h y * X.cond i b y := by
  have hhz : ∀ z, h (X.splice i y z) = h y := fun z =>
    hh (X.splice i y z) y fun α hα => by simp [splice, hα]
  have hterm : ∀ s : σ,
      ∫ z, Real.exp (X.J s (X.splice i y z)) *
          (h (X.splice i y z) * b s (X.splice i y z)) ∂stdG ι =
        h y * ∫ z, Real.exp (X.J s (X.splice i y z)) * b s (X.splice i y z) ∂stdG ι := by
    intro s
    have hfun : (fun z => Real.exp (X.J s (X.splice i y z)) *
          (h (X.splice i y z) * b s (X.splice i y z))) =
        fun z => h y * (Real.exp (X.J s (X.splice i y z)) * b s (X.splice i y z)) := by
      funext z
      rw [hhz z]
      ring
    exact (congr_arg (MeasureTheory.integral (stdG ι)) hfun).trans (integral_const_mul _ _)
  simp only [cond, hterm, ← Finset.mul_sum]
  ring

theorem cond_one (hi : i < X.L) (y : ι → ℝ) : X.cond i (fun _ _ => 1) y = 1 := by
  have hsp : ∀ z, X.splice i y z = fun α => if X.lev α ≤ i then y α else z α := fun _ => rfl
  simp only [cond, mul_one, hsp]
  rw [← X.marginal i hi y, ← Real.exp_add]
  simp

end SpinGlass.Chain
