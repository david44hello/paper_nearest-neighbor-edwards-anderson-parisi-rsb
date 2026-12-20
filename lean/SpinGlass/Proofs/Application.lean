-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Trial
public import SpinGlass.Proofs.Concentration
public import SpinGlass.Proofs.SquaredOverlap
public import SpinGlass.Proofs.Torus
public import SpinGlass.Proofs.Projection

/-! Joint application to networks. These statements separate the
unresolved model inputs from the deductions in the library. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology SpinGlass.SquaredOverlap
namespace SpinGlass

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Scalar} {g : Gain} {C : Cascade}

/-- Uniform application of the site comparison and classical pressure
inputs, and the remaining analytic transition to a cavity subsequence. -/
structure ModelInputs (C : Cascade) (S : Scalar) (A : TrialModel S g E) : Prop where
  temperature : S.β = C.β
  endpoint : S.Q = C.Q
  support : FullSupport C
  gaussian : ∀ M : Network, GaussianMgf M
  pressure : ∀ N, diffuse N → Tendsto (fun m => scalarPressure S.β (N m)) atTop (𝓝 S.P)
  profiles : ∀ N, diffuse N → ∃ (T : ∀ m, Kernel (N m)) (b : ∀ m, Bins (N m)),
    Aux N T ∧ (∃ M, ∀ m, few (N m) (b m) M) ∧
      PairCover S.β S.P N T b A.slopes.comparison
  cavity : ∀ N, diffuse N → Sync C.β N → Extraction C N
  uniqueness : OffDiagonalUniqueness (squareLaw C.μ)
  gram : ∀ᵐ r ∂C.U, Gram r
  identities : GG C.μ C.U

namespace ModelInputs
variable {A : TrialModel S g E} (h : ModelInputs C S A)
include h

theorem synchronization (N : ℕ → Network) (hd : diffuse N) : Sync C.β N := by
  obtain ⟨T,b,hT,hb,hcov⟩ := h.profiles N hd
  obtain ⟨a,ha,hpressure⟩ := A.slopes.pressure_from_comparison A.coeff
  have hc := pressure_suppression S.cold (fun m => h.gaussian (N m)) (h.pressure N hd)
  rw [← h.temperature]
  exact sync_of_pair_cover hd hc ha (hpressure N hd T hT b hb hcov)

theorem limits : NetworkInputs C :=
  fun N hd => ⟨h.cavity N hd (h.synchronization N hd),h.synchronization N hd⟩

theorem identify_signed : Reconstruction C :=
  reconstruction_of_squared C h.uniqueness h.gram h.identities

/-- Root law, conditional sampling law, absolute support, ultrametricity,
signed-past identities and environmental variance. -/
theorem root (N : ℕ → Network) (hd : diffuse N) :
    RootLimit C.β N (signed C) ∧ RootLaws C.β N (signed C) ∧
    absoluteLaw (signed C) = C.μ ∧ 0 < C.Q ∧ C.Q < 1 ∧
    (absoluteLaw (signed C)).support = Set.Icc 0 C.Q ∧
    Ultra (signed C) ∧ GG C.μ (signed C) ∧
    ∀ f : ℝ → ℝ, admissible C f →
      Tendsto (fun m => envVar C.β (N m) f (uniform (N m))) atTop
        (𝓝 ((second C f - mean C f ^ 2) / 3)) := by
  obtain ⟨hc,_⟩ := h.limits N hd
  have hr := h.identify_signed
  have hv := root_convergence hc hr
  obtain ⟨hm,hu,hgg,_⟩ := cascade_properties hc hr
  obtain ⟨h0,h1,hset⟩ := h.support
  exact ⟨hv,root_mixed hv,hm,h0,h1,by rw [hm,hset],hu,hgg,
    fun _ hf => variance_from_extraction hc hr hf⟩

theorem walks (N : ℕ → Network) (hd : diffuse N) (s D : ℕ)
    (w : ∀ m, Selection (N m) s) (hw : ∀ m, Walks (N m) D (w m)) :
    JointLimit C.β N w (signed C) ∧ JointLaws C.β N w (signed C) := by
  obtain ⟨hc,hs⟩ := h.limits N hd
  exact diagonal_transfer (root_convergence hc h.identify_signed) hs (walk_estimate _ _ s D w hw)

theorem torus (N : ℕ → Network) (L : ℕ → ℕ) (ht : TorusFamily N L) (s D : ℕ)
    (x : ∀ m, Fin s → Site (N m)) (hx : ∀ m, Near (N m) D (x m)) :
    JointLimit C.β N (fun m => fixed (N m) (x m)) (signed C) ∧
    JointLaws C.β N (fun m => fixed (N m) (x m)) (signed C) ∧
    ∀ (y : ∀ m, Site (N m)) (f : ℝ → ℝ), admissible C f →
      Tendsto (fun m => envVar C.β (N m) f (atSite (N m) (y m))) atTop
        (𝓝 ((second C f - mean C f ^ 2) / 3)) := by
  obtain ⟨ha,hb⟩ := torus_transfer h.limits h.identify_signed (torus_estimate _) ht hx
  exact ⟨ha,hb,torus_variance_reduced C N L ht (h.limits N (torus_diffuse ht)).1 h.identify_signed⟩

theorem volume (s D : ℕ) (Z : ℕ → ∀ k, ((Fin s → Block k) → ℝ) → ℝ)
    (hz : Periodic C.β s D Z) :
    (∀ (k : ℕ) (F : (Fin s → Block k) → ℝ), Test F →
      Tendsto (fun d => Z d k F) atTop (𝓝 (limitTest (signed C) (diagonal F)))) ∧
    ∀ (k : ℕ) (F : Fin s → Block k → ℝ), (∀ i, Test (F i)) →
      Tendsto (fun d => Z d (s*k) (jointMixed s k F)) atTop
        (𝓝 (limitTest (signed C) (mixed s k F))) := by
  have hh := periodic_test h.limits h.identify_signed (torus_estimate _) hz
  exact ⟨hh,fun _ _ hf => hh _ _ (joint_mixed_test hf)⟩

end ModelInputs
end SpinGlass
