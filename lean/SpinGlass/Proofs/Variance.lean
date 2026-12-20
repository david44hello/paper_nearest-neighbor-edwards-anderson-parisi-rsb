-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Limit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Compute the disjoint-pair moment from two applications of the
conditional identity. All relabelings are justified by exchangeability. -/
public section
noncomputable section
open Filter MeasureTheory Set Topology
namespace SpinGlass

private theorem relabel_integral {C : Cascade} {ν : Measure Arr} (h : Cavity C ν)
    (e : Equiv.Perm ℕ) (F : Arr → ℝ) (hm : Measurable F) :
    (∫ r, F (fun i j => r (e i) (e j)) ∂ν) = ∫ r, F r ∂ν := by
  have hmap : Measurable (fun (r : Arr) (i j : ℕ) => r (e i) (e j)) := by fun_prop
  rw [← integral_map_of_stronglyMeasurable hmap hm.stronglyMeasurable, h.exch e]

theorem moment_relabel {C : Cascade} (h : Cavity C (signed C))
    (hμ : absoluteLaw (signed C) = C.μ) : Relabel C := by
  intro f hf
  have hf' := hf.1
  have hm : Measurable (fun r : Arr => |r 0 1|) := by fun_prop
  have h1 : (∫ r, f |r 0 1| ∂signed C) = mean C f := by
    unfold mean
    rw [← hμ, absoluteLaw, integral_map_of_stronglyMeasurable hm hf'.stronglyMeasurable]
  have h2 : (∫ r, f |r 0 1| * f |r 0 1| ∂signed C) = second C f := by
    have hf2 : Measurable (fun x => f x ^ 2) := by fun_prop
    unfold second
    rw [← hμ, absoluteLaw, integral_map_of_stronglyMeasurable hm hf2.stronglyMeasurable]
    simp only [pow_two]
  let cycle : Equiv.Perm ℕ := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  have e0 : cycle 0 = 1 := by simp [cycle, Equiv.swap_apply_def]
  have e1 : cycle 1 = 2 := by simp [cycle]
  have e2 : cycle 2 = 0 := by simp [cycle, Equiv.swap_apply_def]
  have e3 : cycle 3 = 3 := by simp [cycle, Equiv.swap_apply_def]
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · rw [← h1]
    simpa only [e0,e1] using relabel_integral h cycle (fun r => f |r 0 1|) (by fun_prop)
  · unfold disjointPairs
    simpa only [e0,e1,e2,e3] using
      relabel_integral h cycle (fun r => f |r 0 1| * f |r 2 3|) (by fun_prop)
  · unfold shared
    rw [← relabel_integral h cycle (fun r => f |r 0 1| * f |r 0 2|) (by fun_prop)]
    simp only [e0,e1,e2]
    apply integral_congr_ae
    filter_upwards [h.gram] with r hr
    simp only [hr.1 1 0]
  · unfold shared
    rw [← relabel_integral h (Equiv.swap 0 2) (fun r => f |r 0 1| * f |r 0 2|) (by fun_prop)]
    norm_num [Equiv.swap_apply_def]
    apply integral_congr_ae
    filter_upwards [h.gram] with r hr
    simp only [hr.1 2 1, hr.1 2 0]

private theorem edge_test {f : ℝ → ℝ} (hf : boundedBorel f) {l : ℕ} (i j : Fin l) :
    boundedBorel (fun b : Block l => f |b i j|) := by
  obtain ⟨hm, B, hb⟩ := hf
  exact ⟨by fun_prop, B, fun _ => hb _⟩

theorem disjoint_moment {C : Cascade} (hx : Relabel C) (hg : GG C.μ (signed C))
    {f : ℝ → ℝ} (hf : boundedBorel f) :
    disjointPairs (signed C) f - mean C f ^ 2 = (second C f - mean C f ^ 2) / 3 := by
  obtain ⟨h01, hsq, h12, hdis, hs1, hs2⟩ := hx f hf
  have htwo := hg 2 (by decide) _ f (edge_test hf 0 1) hf
  have hthree := hg 3 (by decide) _ f (edge_test hf 1 2) hf
  norm_num [crop, Finset.sum_range_succ] at htwo hthree
  rw [h01, hsq] at htwo
  rw [h12, hdis, hs1, hs2] at hthree
  unfold shared at hthree
  unfold mean at *
  linarith only [htwo,hthree]

theorem variance_limit {C : Cascade} {N : ℕ → Network}
    (hc : Extraction C N) (hr : Reconstruction C) (hp : MomentTransfer C)
    {f : ℝ → ℝ} (hf : admissible C f) :
    Tendsto (fun m => envVar C.β (N m) f (uniform (N m))) atTop
      (𝓝 ((second C f - mean C f ^ 2) / 3)) := by
  obtain ⟨hμ, _, hg, _⟩ := cascade_properties hc hr
  obtain ⟨h⟩ := cascade_cavity hc hr
  obtain ⟨h1,h2⟩ := hp N f hf (root_convergence hc hr) hμ
  rw [← disjoint_moment (moment_relabel h hμ) hg hf.1]
  exact h2.sub (h1.pow 2)

end SpinGlass
