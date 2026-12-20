-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Vector
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import SpinGlass.Proofs.Attainment
public import Mathlib.Topology.Order.IsLUB
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs
variable {k : ℕ}

variable {F : Flow k} {ν : Law k} {p r y : Path k}

/-- At an optimum use a feasible segment toward a supporting slope.
The common lower bound is varied before taking the right derivative.
This avoids differentiating an extended-valued conjugate. -/
private theorem contact (e : Evolution F) (hν : supported F.μ ν) (s : Selection F ν)
    (hp : Best F ν p) (hy : y = F.shift p) (hy2 : Q2 y)
    (hr : Box (secondLaw ν) r) (hs : IsSlope (F.φ ν) y r) :
    F.pay ν p y = F.solution ν := by
  let f : ℝ → ℝ := fun a => F.t * F.H (mix a p r)
  let D := (pair y r - pair F.q r) - (pair y p - pair F.q p)
  have hf : HasDerivWithinAt f D (Ici 0) 0 := by
    dsimp only [D]
    rw [hy]
    exact s.derivative p r hp.1 hr
  have hlim : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 D) :=
    (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 from lt_irrefl _)).mp
      (hf.mono Ioi_subset_Ici_self)
  have h0 : f 0 = F.t * F.H p := by simp [f, mix]
  have hD : D ≤ D + F.solution ν - F.pay ν p y := by
    apply le_of_tendsto hlim
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with a ha
    have hm := e.cone.mixInf p r hp.1.1 hr.1 a ⟨ha.1.le,ha.2⟩
    have hb : F.solution ν + a * (F.pay ν p y - F.solution ν - D) +
        (f a - f 0) ≤ F.solution ν := by
      apply (fixed_law F e ν hν).1
      refine ⟨mix a p r, hm, ?_⟩
      intro z hz
      have h1 := mul_le_mul_of_nonneg_left (hp.2 z hz.1) (sub_nonneg.mpr ha.2)
      have h2 := mul_nonneg ha.1.le (hs z hz.1).1
      rw [h0]
      unfold Flow.pay at h1 ⊢
      rw [e.cone.right F.q p r F.path hp.1.1 hr.1,
        e.cone.right z p r hz.1 hp.1.1 hr.1]
      dsimp only [f, D]
      linarith only [h1, h2]
    rw [slope_def_field, sub_zero, div_le_iff₀ ha.1]
    linarith only [hb]
  exact le_antisymm (by linarith only [hD]) (hp.2 y hy2)

private theorem best_gradient (e : Evolution F) (s : Selection F ν) (hp : Best F ν p)
    (hy : Q2 y) (he : F.pay ν p y = F.solution ν)
    (hr : Box (secondLaw ν) r) (hs : IsSlope (F.φ ν) y r) :
    Best F ν r ∧ dualLE p r := by
  have hsup : Supports (F.φ ν) y p := by
    intro z hz
    have hu := hp.2 z hz
    unfold Flow.pay at he hu
    linarith only [hu,he]
  obtain ⟨horth,hle⟩ := support_order e.cone hy
    (cone_linear e.cone hy hp.1.1) (cone_linear e.cone hy hr.1) hsup hs
  obtain ⟨u,hu,hm⟩ := s.mean (cov_proper e) p r hp.1 hr
  have hH : F.H p ≤ F.H r := by linarith only [hm,hle u hu]
  refine ⟨⟨hr, fun z hz => ?_⟩,hle⟩
  unfold Flow.pay at he ⊢
  linarith only [(hs z hz).1, he, horth, hle F.q F.path,
    mul_le_mul_of_nonneg_left hH F.time]

/-- The extra linear functional rules out a nonzero boundary normal.
Consequently the same path attains the value on the intersection of
both restricted domains. -/
private theorem selected (e : Evolution F) (hν : supported F.μ ν) (s : Selection F ν) :
    ∃ y, Q2 y ∧ Fixed F ν y ∧ Restricted F ν y ∧ F.trial ν y = F.solution ν := by
  obtain ⟨p,hp,htie⟩ := choose_best e hν s
  let y := F.shift p
  obtain ⟨hy,hres⟩ := s.admissible (cov_proper e) p hp.1
  obtain ⟨hr,hs⟩ := gradient_data s hy
  have he := contact e hν s hp rfl hy hr hs
  obtain ⟨hg,hdual⟩ := best_gradient e s hp hy he hr hs
  have hpEq : p = F.g ν y := by
    by_contra hne
    exact (htie _ hg).not_gt (s.strict p _ hp.1.1 hr.1 hdual hne)
  refine ⟨y,hy,?_,hres,?_⟩
  · unfold Fixed
    rw [← hpEq]
  · unfold Flow.trial
    rw [← hpEq]
    exact he

theorem single_maximum {k : ℕ} (F : Flow k) (e : Evolution F)
    (ν : Law k) (hν : supported F.μ ν) (s : Selection F ν) :
    (∀ y, Q2 y → Box (secondLaw ν) (F.g ν y) ∧ IsSlope (F.φ ν) y (F.g ν y) ∧
      ∀ p, SymmetricL2 p → IsSlope (F.φ ν) y p →
        p =ᵐ[volume.restrict unitTime] F.g ν y) ∧
    MaxOver F ν (fun _ => True) := by
  constructor
  · intro y hy
    obtain ⟨hb,hs⟩ := gradient_data s hy
    exact ⟨hb,hs,fun _ hp hsl => gradient_unique e.cone s hy hp hsl⟩
  · obtain ⟨y,hy,_,_,he⟩ := selected e hν s
    refine ⟨⟨y,hy,True.intro,he.symm⟩,?_⟩
    rintro _ ⟨z,hz,_,rfl⟩
    exact trial_le e hν s hz

theorem stationary_maximizer {k : ℕ} (F : Flow k) (e : Evolution F)
    (ν : Law k) (hν : supported F.μ ν) (s : Selection F ν) :
    ∃ y p, Q2 y ∧ Box (secondLaw ν) p ∧ y = F.shift p ∧ p = F.g ν y ∧
      F.trial ν y = F.solution ν := by
  obtain ⟨y,hy,hfix,_,he⟩ := selected e hν s
  exact ⟨y,F.g ν y,hy,(gradient_data s hy).1,hfix,rfl,he⟩

theorem restricted_maxima {k : ℕ} (F : Flow k) (e : Evolution F)
    (ν : Law k) (hν : supported F.μ ν) (s : Selection F ν) :
    MaxOver F ν (Fixed F ν) ∧ MaxOver F ν (Restricted F ν) ∧
      MaxOver F ν (fun y => Fixed F ν y ∧ Restricted F ν y) := by
  obtain ⟨y,hy,hfix,hres,he⟩ := selected e hν s
  have hmax : ∀ P : Path k → Prop, P y → MaxOver F ν P := by
    intro P hP
    refine ⟨⟨y,hy,hP,he.symm⟩,?_⟩
    rintro _ ⟨z,hz,_,rfl⟩
    exact trial_le e hν s hz
  exact ⟨hmax _ hfix, hmax _ hres, hmax _ ⟨hfix,hres⟩⟩

end SpinGlass.Vector.Proofs
