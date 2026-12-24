-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomExch
public import SpinGlass.Proofs.MomNet
public import SpinGlass.Proofs.MomNorm

/-! The deviation (6.9) of `S (f - Π f)` in the independent systems on the bins. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

/-- The rate `γ` does not depend on the partition. -/
theorem mask_bound (β : ℝ) (I : Type) [Fintype I] [DecidableEq I] {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ b : ℝ, 0 < γ ∧ 0 < b ∧ ∀ N : Network, (∀ x y, N.S x y ≤ b) →
      ∀ (M : ℕ) (part : Site N → Fin M) (φ : (I → Bool) → ℝ), (∀ s, |φ s| ≤ 1) →
        annProb (I := I) β (binNet N part) {σ | δ ≤ avg N fun x => |act N.S (fun y =>
          φ (fun a => σ a y) - act (binKernel part) (fun y => φ fun a => σ a y) y) x|} ≤
          Real.exp (-γ * N.n) := by
  obtain ⟨b, hb, hnet⟩ := image_net (θ := δ ^ 2 / 256) (by positivity)
  refine ⟨δ ^ 2 / 256, b, by positivity, hb, fun N hN M part φ hφ => ?_⟩
  obtain ⟨net, hcard, hw, happ⟩ := hnet N hN
  have hn : (0 : ℝ) < N.n := by exact_mod_cast N.positive
  let D : (I → Spin N) → Site N → ℝ := fun σ y =>
    φ (fun a => σ a y) - act (binKernel part) (fun y => φ fun a => σ a y) y
  have hD : ∀ σ y, |D σ y| ≤ 2 := fun σ y => (abs_sub _ _).trans (by
    have h1 := hφ fun a => σ a y
    have h2 := abs_act_le (binKernel_isKernel part) (v := fun y => φ fun a => σ a y)
      (fun y => hφ _) y
    linarith)
  let E : {w // w ∈ net} → Set (I → Spin (binNet N part)) := fun w =>
    {σ | δ / 2 ≤ avg N fun x => w.1 x * D σ x}
  -- the supremum over the image of the cube is almost attained on the net
  have hsub : {σ : I → Spin (binNet N part) | δ ≤ avg N fun x => |act N.S (D σ) x|} ⊆ ⋃ w, E w := by
    intro σ hσ
    let s : Site N → ℝ := fun x => if 0 ≤ act N.S (D σ) x then 1 else -1
    have hs1 : ∀ x, |s x| ≤ 1 := by intro x; simp only [s]; split_ifs <;> simp
    have hsd : ∀ x, |act N.S (D σ) x| = s x * act N.S (D σ) x := by
      intro x
      simp only [s]
      split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.mp h), neg_one_mul]
    obtain ⟨w, hwn, hwa⟩ := happ s hs1
    refine Set.mem_iUnion.mpr ⟨⟨w, hwn⟩, ?_⟩
    have h1 : δ ≤ avg N fun x => act N.S s x * D σ x := by
      have h2 : δ ≤ avg N fun x => |act N.S (D σ) x| := hσ
      simp only [hsd] at h2
      rwa [act_symm N N.symm] at h2
    have h3 : avg N (fun x => act N.S s x * D σ x) ≤
        avg N (fun x => w x * D σ x) + 2 * avg N fun x => |act N.S s x - w x| := by
      rw [← avg_mul, ← avg_add]
      refine avg_mono N fun x => ?_
      have h4 : (act N.S s x - w x) * D σ x ≤ |act N.S s x - w x| * 2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hD σ x) (abs_nonneg _)
      linarith
    have h5 : avg N (fun x => |act N.S s x - w x|) ≤ δ / 16 := by
      refine (avg_abs_le_sqrt N _).trans ?_
      rw [← Real.sqrt_sq (show 0 ≤ δ / 16 by positivity)]
      refine Real.sqrt_le_sqrt (hwa.trans (le_of_eq (by ring)))
    change δ / 2 ≤ avg N fun x => w x * D σ x
    linarith
  -- one member of the net
  have hE : ∀ w, annProb β (binNet N part) (E w) ≤ Real.exp (-(δ ^ 2 / 128) * N.n) := by
    intro w
    set t : ℝ := δ / 32 with ht
    have h1 := exch_mgf (I := I) β N part hφ (hw w.1 w.2) t
    have h2 : annProb β (binNet N part) (E w) ≤ annMean (I := I) β (binNet N part) fun σ =>
        Real.exp (-(t * (N.n * (δ / 2)))) * Real.exp (t * ∑ x, w.1 x * D σ x) := by
      refine annMean_mono fun σ => ?_
      rw [← Real.exp_add]
      by_cases hσ : σ ∈ E w
      · rw [Set.indicator_of_mem hσ]
        refine Real.one_le_exp ?_
        have h3 : δ / 2 ≤ avg N fun x => w.1 x * D σ x := hσ
        unfold avg at h3
        rw [le_div_iff₀ hn] at h3
        have h4 : t * (N.n * (δ / 2)) ≤ t * ∑ x, w.1 x * D σ x :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      · rw [Set.indicator_of_notMem hσ]; exact (Real.exp_pos _).le
    refine h2.trans ?_
    rw [annMean_mul]
    calc _ ≤ Real.exp (-(t * (N.n * (δ / 2)))) * Real.exp (8 * t ^ 2 * N.n) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ _ := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (le_of_eq (by rw [ht]; ring))
  calc _ ≤ annProb β (binNet N part) (⋃ w, E w) := annProb_mono hsub
    _ ≤ Fintype.card {w // w ∈ net} * Real.exp (-(δ ^ 2 / 128) * N.n) := annProb_iUnion_le _ hE
    _ ≤ Real.exp (δ ^ 2 / 256 * N.n) * Real.exp (-(δ ^ 2 / 128) * N.n) := by
        rw [Fintype.card_coe]; gcongr
    _ ≤ _ := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (le_of_eq (by ring))

end SpinGlass
