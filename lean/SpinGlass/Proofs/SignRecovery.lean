-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Limits
public import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace SpinGlass

/-- Reconstruction of the nonnegative array, before adding replica signs. -/
def AbsoluteReconstruction (C : Cascade) :=
  ∀ (ν : Measure Arr) (_ : Cavity C ν), absoluteLaw ν = C.μ → Ultra ν →
    GG C.μ ν → ν.map (fun r i j => |r i j|) = C.U

namespace SignRecovery

def act (e : ℕ → Bool) (r : Arr) : Arr :=
  fun i j => signVal (e i) * signVal (e j) * r i j

def magnitude (r : Arr) : Arr := fun i j => |r i j|

private def tag (x : ℝ) : Bool := decide (0 ≤ x)

private theorem tag_spec (x : ℝ) : x * signVal (tag x) = |x| := by
  by_cases hx : 0 ≤ x
  · simp [tag, signVal, hx, abs_of_nonneg hx]
  · simp [tag, signVal, hx, abs_of_neg (lt_of_not_ge hx)]

private theorem triangle_sign {a b x : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : 0 ≤ a*b*x) : signVal (tag a) * signVal (tag b) * |x| = x := by
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  calc
    _ = (a * signVal (tag a)) * (b * signVal (tag b)) * |x| := by ring
    _ = |a*b*x| := by rw [tag_spec, tag_spec, abs_mul, abs_mul]
    _ = _ := abs_of_nonneg ht

/-- Nonzero entries form an equivalence relation. Coherence determines
every nonzero edge from signs at its two endpoints relative to a common
representative. This is pointwise, even for infinitely many components. -/
theorem choose_signs (r : Arr) (hs : ∀ i j, r i j = r j i) (hd : ∀ i, r i i = 1)
    (hu : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → min |r i j| |r j k| ≤ |r i k|)
    (ht : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 ≤ r i j * r j k * r i k) :
    ∃ e : ℕ → Bool, act e (magnitude r) = r := by
  have refl : ∀ i, r i i ≠ 0 := fun i => by rw [hd]; exact one_ne_zero
  have trans : ∀ i j k, r i j ≠ 0 → r j k ≠ 0 → r i k ≠ 0 := by
    intro i j k hij hjk
    by_cases h1 : i = j
    · rwa [h1]
    by_cases h2 : j = k
    · rwa [← h2]
    by_cases h3 : i = k
    · rw [h3]; exact refl k
    exact abs_pos.mp ((lt_min (abs_pos.mpr hij) (abs_pos.mpr hjk)).trans_le (hu i j k h1 h2 h3))
  let S : Setoid ℕ :=
    ⟨fun i j => r i j ≠ 0, refl, fun {i j} hij => by rw [hs]; exact hij, fun {i j k} => trans i j k⟩
  let rep (i : ℕ) := (Quotient.mk S i).out
  have connected (i : ℕ) : r (rep i) i ≠ 0 := Quotient.mk_out (s := S) i
  have tri (i j k : ℕ) : 0 ≤ r i j * r j k * r i k := by
    by_cases h1 : i = j
    · subst i; rw [hd,one_mul]; exact mul_self_nonneg _
    by_cases h2 : j = k
    · subst k; rw [hd,mul_one]; exact mul_self_nonneg _
    by_cases h3 : i = k
    · subst k; rw [hd,mul_one,hs j i]; exact mul_self_nonneg _
    exact ht i j k h1 h2 h3
  refine ⟨fun i => tag (r (rep i) i), ?_⟩
  funext i j
  change signVal (tag (r (rep i) i)) * signVal (tag (r (rep j) j)) * |r i j| = r i j
  by_cases h : r i j = 0
  · rw [h,abs_zero,mul_zero]
  have same : rep i = rep j :=
    congrArg Quotient.out (show Quotient.mk S i = Quotient.mk S j from Quotient.sound h)
  rw [← same]
  apply triangle_sign (connected i) (trans (rep i) i j (connected i) h)
  rw [mul_right_comm]
  exact tri _ _ _

def composeSign (a b : Bool) := if a then b else !b
def translate (e w : ℕ → Bool) : ℕ → Bool := fun i => composeSign (e i) (w i)

private theorem compose_iff (a b c : Bool) : composeSign a b = c ↔ b = composeSign a c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem sign_mul (a b : Bool) :
    signVal (composeSign a b) = signVal a * signVal b := by
  cases a <;> cases b <;> norm_num [composeSign,signVal]

theorem act_translate (e w : ℕ → Bool) (r : Arr) :
    act w (act e r) = act (translate e w) r := by
  funext i j
  simp only [act, translate, sign_mul]
  ring

theorem signs_probability (C : Cascade) : IsProbabilityMeasure C.signs := by
  constructor
  simpa using C.fair 0 (fun _ => false)

private def initial (n : ℕ) (w : ℕ → Bool) : Fin n → Bool := fun i => w i.val

private theorem measurable_initial (n : ℕ) : Measurable (initial n) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

private theorem meas_translate (e : ℕ → Bool) : Measurable (translate e) :=
  Measurable.of_eval fun i => (measurable_of_finite (composeSign (e i))).comp (measurable_pi_apply i)

private theorem initial_invariant (C : Cascade) (e : ℕ → Bool) (n : ℕ) :
    (C.signs.map (translate e)).map (initial n) = C.signs.map (initial n) := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_map (measurable_initial n) (meas_translate e),
      Measure.map_apply ((measurable_initial n).comp (meas_translate e)) (measurableSet_singleton _),
      Measure.map_apply (measurable_initial n) (measurableSet_singleton _)]
  have hl : (initial n ∘ translate e) ⁻¹' {a} =
      {w : ℕ → Bool | ∀ i : Fin n, w i.val = composeSign (e i.val) (a i)} := by
    ext w
    simp only [mem_preimage, mem_singleton_iff, Function.comp_apply, funext_iff,
      initial, translate, compose_iff, mem_ofPred_eq]
  have hr : initial n ⁻¹' {a} =
      {w : ℕ → Bool | ∀ i : Fin n, w i.val = a i} := by
    ext w
    exact funext_iff
  rw [hl,hr,C.fair n (fun i => composeSign (e i.val) (a i)),C.fair n a]

/-- The prescribed initial sign cylinders determine the entire law,
which is invariant under multiplication by any fixed sign sequence. -/
theorem signs_invariant (C : Cascade) (e : ℕ → Bool) :
    C.signs.map (translate e) = C.signs := by
  have : IsProbabilityMeasure C.signs := signs_probability C
  let P (I : Finset ℕ) : Measure (I → Bool) :=
    C.signs.map (I.restrict (π := fun _ => Bool))
  have hP : IsProjectiveLimit (α := fun _ : ℕ => Bool) C.signs P := fun _ => rfl
  refine IsProjectiveLimit.unique ?_ hP
  intro I
  let n := I.sup id + 1
  let includeIndex (i : I) : Fin n := ⟨i.val,Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  let extract (a : Fin n → Bool) (i : I) := a (includeIndex i)
  have hm : Measurable extract := measurable_of_finite _
  have he := congrArg (Measure.map extract) (initial_invariant C e n)
  rw [Measure.map_map hm (measurable_initial n), Measure.map_map hm (measurable_initial n)] at he
  exact he


private def sample (z : Arr × (ℕ → Bool)) := act z.2 z.1

private theorem measurable_sample : Measurable sample := by
  have hm : Measurable signVal := measurable_of_finite _
  unfold sample act
  fun_prop

private theorem measurable_mag : Measurable magnitude := by
  unfold magnitude
  fun_prop

/-- For a fixed orbit, absorb its vertex signs into the independent
sign sample. The orbit representative can be chosen separately at each
array after the measurable section functions have been defined. -/
private theorem orbit_section (C : Cascade) {s : Set Arr} (hs : MeasurableSet s)
    {r : Arr} (hr : ∃ e, act e (magnitude r) = r) :
    C.signs (Prod.mk (magnitude r) ⁻¹' (sample ⁻¹' s)) =
      C.signs (Prod.mk r ⁻¹' (sample ⁻¹' s)) := by
  obtain ⟨e,he⟩ := hr
  have hsec := measurable_prodMk_left (x := magnitude r) (measurable_sample hs)
  have hmap := Measure.map_apply (μ := C.signs) (meas_translate e) hsec
  rw [signs_invariant C e] at hmap
  rw [hmap]
  congr 1
  ext w
  change act (translate e w) (magnitude r) ∈ s ↔ act w r ∈ s
  rw [← act_translate,he]

/-- Integrating first over the array uses the full replica-flip
invariance. Integrating first over the signs identifies its law with
the independent signing of the magnitude law. -/
theorem array_law {C : Cascade} {ν : Measure Arr} (h : Cavity C ν)
    (hu : Ultra ν) (ht : Coherent ν) (ha : ν.map magnitude = C.U) :
    ν = signed C := by
  have : IsProbabilityMeasure ν := h.prob
  have : IsProbabilityMeasure C.signs := signs_probability C
  ext s hs
  let B := sample ⁻¹' s
  have hB : MeasurableSet B := measurable_sample hs
  have hf (e : ℕ → Bool) : ν ((fun r => (r,e)) ⁻¹' B) = ν s := by
    have hact : Measurable (act e) := measurable_sample.comp measurable_prodMk_right
    change ν (act e ⁻¹' s) = ν s
    rw [← Measure.map_apply hact hs]
    exact congrArg (fun m : Measure Arr => m s) (h.flips e)
  have hp : (ν.prod C.signs) B = ν s := by
    rw [Measure.prod_apply_symm hB]
    simp only [hf, lintegral_const, measure_univ, mul_one]
  change ν s = ((C.U.prod C.signs).map sample) s
  rw [Measure.map_apply measurable_sample hs]
  change ν s = (C.U.prod C.signs) B
  rw [← hp, Measure.prod_apply hB, Measure.prod_apply hB, ← ha,
    lintegral_map (measurable_measure_prodMk_left hB) measurable_mag]
  apply lintegral_congr_ae
  filter_upwards [h.gram, hu, ht] with r hg hU hT
  exact (orbit_section C hs (choose_signs r hg.1 hg.2.1 hU hT)).symm

end SignRecovery

/-- Nonnegative-array reconstruction suffices for full signed reconstruction. -/
theorem reconstruction_of_absolute (C : Cascade) (ha : AbsoluteReconstruction C) :
    Reconstruction C := by
  intro ν h hm hu hg ht
  exact SignRecovery.array_law h hu ht (ha ν h hm hu hg)

end SpinGlass
