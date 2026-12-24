-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapDefs

/-! Summation by parts over the sites. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

variable {k : ℕ} (N : Network)

private theorem pair_sum_right_aux {ι : Type*} (s : Finset ι) {f : ι → Path k} {g : Path k}
    (h : ∀ i ∈ s, L2P (f i)) (hg : L2P g) :
    L2P (∑ i ∈ s, f i) ∧ pair g (∑ i ∈ s, f i) = ∑ i ∈ s, pair g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using L2P.zero, by simp⟩
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (by simp [hj])
    rw [Finset.sum_insert hi, Finset.sum_insert hi, pair_add_right hg (h i (by simp)) h1, h2]
    exact ⟨(h i (by simp)).add h1, rfl⟩

private theorem mean_right {Y : Site N → Path k} (hY : ∀ x, L2P (Y x)) {g : Path k} (hg : L2P g)
    (x : Site N) : pair g (∑ y, N.S x y • Y y) = ∑ y, N.S x y * pair g (Y y) := by
  rw [(pair_sum_right_aux _ (fun y _ => (hY y).smul (N.S x y)) hg).2]
  simp only [pair_smul_right]

private theorem col (f : Site N → ℝ) : ∑ x, ∑ y, N.S x y * f y = ∑ x, f x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  simp only [N.symm _ y, N.row, one_mul]

private theorem rowsum (f : Site N → ℝ) : ∑ x, ∑ y, N.S x y * f x = ∑ x, f x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, N.row, one_mul]

private theorem swap (F : Site N → Site N → ℝ) :
    ∑ x, ∑ y, N.S x y * F y x = ∑ x, ∑ y, N.S x y * F x y := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [N.symm y x]

theorem dirichlet {X Y : Site N → Path k} (hX : ∀ x, L2P (X x)) (hY : ∀ x, L2P (Y x)) :
    avg N (fun x => pair (X x) (∑ y, N.S x y • Y y - Y x)) =
      -(avg N fun x => ∑ y, N.S x y * pair (X x - X y) (Y x - Y y)) / 2 := by
  have h1 : ∀ x, pair (X x) (∑ y, N.S x y • Y y - Y x) =
      ∑ y, N.S x y * pair (X x) (Y y) - pair (X x) (Y x) := fun x => by
    rw [pair_sub_right (hX x) (pair_sum_right_aux _ (fun y _ => (hY y).smul (N.S x y)) (hX x)).1
      (hY x), mean_right N hY (hX x)]
  have h2 : ∀ x y, N.S x y * pair (X x - X y) (Y x - Y y) = N.S x y * pair (X x) (Y x) -
      N.S x y * pair (X x) (Y y) - N.S x y * pair (X y) (Y x) + N.S x y * pair (X y) (Y y) :=
    fun x y => by
      rw [pair_sub_left (hX x) (hX y) ((hY x).sub (hY y)), pair_sub_right (hX x) (hY x) (hY y),
        pair_sub_right (hX y) (hY x) (hY y)]
      ring
  simp only [avg, h1, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [col N fun y => pair (X y) (Y y), rowsum N fun x => pair (X x) (Y x),
    swap N fun x y => pair (X x) (Y y)]
  ring

/-- The form of `S` is at least minus the square of the norm. -/
theorem pathForm_ge {X : Site N → Path k} (hX : ∀ x, L2P (X x)) :
    -(avg N fun x => pair (X x) (X x)) ≤ pathForm N X := by
  have h1 : ∀ x y, -(N.S x y * pair (X x) (X x) + N.S x y * pair (X y) (X y)) / 2 ≤
      N.S x y * pair (X x) (X y) := fun x y => by
    have h2 := pair_self_nonneg (X x + X y)
    rw [pair_add_left (hX x) (hX y) ((hX x).add (hX y)), pair_add_right (hX x) (hX x) (hX y),
      pair_add_right (hX y) (hX x) (hX y), pair_comm (X y) (X x)] at h2
    nlinarith [N.nonneg x y]
  have h3 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 x y
  simp only [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib] at h3
  rw [col N fun y => pair (X y) (X y), rowsum N fun x => pair (X x) (X x)] at h3
  unfold pathForm avg
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem pathForm_add {X Y : Site N → Path k} (hX : ∀ x, L2P (X x)) (hY : ∀ x, L2P (Y x)) :
    pathForm N (fun x => X x + Y x) = pathForm N X +
      2 * avg N (fun x => pair (Y x) (∑ y, N.S x y • X y)) + pathForm N Y := by
  have h1 : ∀ x y, N.S x y * pair (X x + Y x) (X y + Y y) = N.S x y * pair (X x) (X y) +
      N.S x y * pair (Y y) (X x) + N.S x y * pair (Y x) (X y) + N.S x y * pair (Y x) (Y y) :=
    fun x y => by
      rw [pair_add_left (hX x) (hY x) ((hX y).add (hY y)), pair_add_right (hX x) (hX y) (hY y),
        pair_add_right (hY x) (hX y) (hY y), pair_comm (X x) (Y y)]
      ring
  simp only [pathForm, avg, h1, mean_right N hX (hY _), Finset.sum_add_distrib]
  rw [swap N fun x y => pair (Y x) (X y)]
  ring

end SpinGlass.Gap
