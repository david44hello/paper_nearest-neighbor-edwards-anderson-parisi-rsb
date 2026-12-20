-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.TiltUnion
import Mathlib.Tactic.Positivity

/-! The pair tilt is asymptotically free along any choice of interpolation
times. The class cover and its errors can depend on that choice. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset

namespace SpinGlass

theorem tilt_cover_limit {β a P : ℝ} (hβ : 1 < β) (ha : 0 < a)
    (N : ℕ → Network) (b : ∀ m, Bins (N m))
    (t : ℕ → ℝ) (ht : ∀ m, t m ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ m, GaussianMgf (interpolation (N m) (b m) (t m) (ht m)))
    (hcut : Tendsto (fun m => cut (N m) (b m)) atTop (𝓝 0))
    (hc : PairCover β P (fun m => interpolation (N m) (b m) (t m) (ht m))
      (fun m => (N m).S) b (PairBound a)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      tiltedPressure β (interpolation (N m) (b m) (t m) (ht m))
        (charge (N m) (b m) a) univ ≤ 2*P + ε := by
  obtain ⟨count,err,hcount,herr,hcov⟩ := hc
  intro ε hε
  have hb : 0 < β := zero_lt_one.trans hβ
  let u := ε / (8*β^2)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u * (8*β^2) = ε := div_mul_cancel₀ _ (by positivity)
  have hf : Tendsto (fun m => err m + a * (22*cut (N m) (b m) + 2*err m))
      atTop (𝓝 0) := by
    simpa using herr.add (((hcut.const_mul 22).add (herr.const_mul 2)).const_mul a)
  have smallCount : Tendsto (fun m => (u+1) * (Real.log ((count m:ℝ)+1) / (N m).n))
      atTop (𝓝 0) := by
    change Tendsto (fun m => Real.log ((count m:ℝ)+1) / (N m).n) atTop (𝓝 0) at hcount
    simpa using hcount.const_mul (u+1)
  filter_upwards [hf.eventually_lt_const (show (0:ℝ) < ε/2 by positivity),
    smallCount.eventually_lt_const (show 0 < u*ε/4 by positivity)] with m hsmall hcnt
  let M := interpolation (N m) (b m) (t m) (ht m)
  let V := charge (N m) (b m) a
  let B := 2*P + err m + a*(22*cut (N m) (b m) + 2*err m)
  obtain ⟨classes,bins,r,hall,hrow⟩ := hcov m
  have hp (i) (hi : (classes i).Nonempty) : tiltedPressure β M V (classes i) ≤ B := by
    obtain ⟨_,hmatch,hpressure⟩ := hrow i
    refine tilted_class (N := N m) hb.le (b m) (bins i) (t m) (ht m) (hg m)
      (r := r i) ha hi ?_ (hpressure _ hi (Finset.Subset.refl _))
    intro σ hσ
    obtain ⟨he,hp,_,hm⟩ := hmatch σ hσ
    exact ⟨he,hp,hm⟩
  have h := tilted_union (N := M) hb.le (hg m) V classes hall hp u hu
  have hn : (0:ℝ) < (N m).n := Nat.cast_pos.mpr (N m).positive
  rw [← mul_div_assoc] at hcnt
  have hcnt' := (div_lt_iff₀ hn).mp hcnt
  change u * ((N m).n : ℝ) * (tiltedPressure β M V univ - B) ≤
    (u+1) * Real.log ((count m:ℝ)+1) + 2*u^2*β^2*(N m).n at h
  have hB : B ≤ 2*P + ε/2 := by unfold B; linarith only [hsmall]
  have hscale := congrArg (fun x : ℝ => u * (N m).n * x) hu'
  change tiltedPressure β M V univ ≤ _
  apply le_of_mul_le_mul_left _ (mul_pos hu hn)
  linarith only [h,hcnt',hscale,mul_le_mul_of_nonneg_left hB (mul_pos hu hn).le]

end SpinGlass
