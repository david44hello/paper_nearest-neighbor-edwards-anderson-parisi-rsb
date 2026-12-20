-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Limits
public import SpinGlass.Defs.Pressure
public import SpinGlass.Defs.TwoSpin
public import SpinGlass.Defs.Vector
import SpinGlass.Proofs.Covariance
import SpinGlass.Proofs.Selection
import SpinGlass.Proofs.Pressure
import SpinGlass.Proofs.Scalar
import SpinGlass.Proofs.TwoSpin
import SpinGlass.Proofs.Variance
import SpinGlass.Proofs.Torus

@[expose] public section
open MeasureTheory Filter Topology Set

namespace SpinGlass

/-- Theorem 1.1(a). The uniform root and its random sampling law. -/
theorem uniform_root (C : Cascade) (N : ℕ → Network) (hd : diffuse N)
    (hc : Extraction C N) (hr : Reconstruction C) :
    RootLimit C.β N (signed C) ∧ RootLaws C.β N (signed C) := by
  -- Diffuseness enters the supplied network estimates.
  have h := root_convergence hc hr
  exact ⟨h,root_mixed h⟩

/-- Theorem 1.1(b). Joint convergence to diagonal copies for bounded walks. -/
theorem walk_joint (C : Cascade) (N : ℕ → Network) (hd : diffuse N)
    (hc : Extraction C N) (hr : Reconstruction C)
    (hs : Sync C.β N) (he : WalkEstimate C.β N)
    (s D : ℕ) (w : ∀ m, Selection (N m) s) (hw : ∀ m, Walks (N m) D (w m)) :
    JointLimit C.β N w (signed C) ∧ JointLaws C.β N w (signed C) := by
  -- The walk estimate follows from the finite Gibbs model.
  exact diagonal_transfer (root_convergence hc hr) hs (walk_estimate C.β N s D w hw)

/-- Theorem 1.1(c). Uniformity via arbitrary sequences of side lengths and sites. -/
theorem torus_joint (C : Cascade) (hi : NetworkInputs C) (hr : Reconstruction C)
    (he : TorusEstimate C.β) (N : ℕ → Network) (L : ℕ → ℕ) (ht : TorusFamily N L)
    (s D : ℕ) (x : ∀ m, Fin s → Site (N m)) (hx : ∀ m, Near (N m) D (x m)) :
    JointLimit C.β N (fun m => fixed (N m) (x m)) (signed C) ∧
    JointLaws C.β N (fun m => fixed (N m) (x m)) (signed C) := by
  exact torus_transfer hi hr (torus_estimate _) ht hx

/-- Theorem 1.1(d). Take a subsequential periodic volume limit first. -/
theorem volume_first (C : Cascade) (hi : NetworkInputs C) (hr : Reconstruction C)
    (he : TorusEstimate C.β) (s D : ℕ) (Z : ℕ → ∀ k, ((Fin s → Block k) → ℝ) → ℝ)
    (hz : Periodic C.β s D Z) :
    (∀ (k : ℕ) (F : (Fin s → Block k) → ℝ), Test F →
      Tendsto (fun d => Z d k F) atTop (𝓝 (limitTest (signed C) (diagonal F)))) ∧
    ∀ (k : ℕ) (F : Fin s → Block k → ℝ), (∀ i, Test (F i)) →
      Tendsto (fun d => Z d (s*k) (jointMixed s k F)) atTop
        (𝓝 (limitTest (signed C) (mixed s k F))) := by
  exact ⟨periodic_test hi hr (torus_estimate _) hz, fun _ _ hf =>
    periodic_test hi hr (torus_estimate _) hz _ _ (joint_mixed_test hf)⟩

/-- Theorem 1.1(e). Absolute marginal and its full support. -/
theorem absolute_support (C : Cascade) (N : ℕ → Network)
    (hc : Extraction C N) (hr : Reconstruction C) (hl : FullSupport C) :
    absoluteLaw (signed C) = C.μ ∧ 0 < C.Q ∧ C.Q < 1 ∧
    (absoluteLaw (signed C)).support = Set.Icc 0 C.Q := by
  have hm := (cascade_properties hc hr).1
  exact ⟨hm,hl.1,hl.2.1,by rw [hm,hl.2.2]⟩

/-- Theorem 1.1(f). Ultrametric absolute overlaps. -/
theorem ultrametric (C : Cascade) (N : ℕ → Network)
    (hc : Extraction C N) (hr : Reconstruction C) : Ultra (signed C) := by
  exact (cascade_properties hc hr).2.1

/-- Theorem 1.1(g). Condition on the full signed past. -/
theorem conditional_identity (C : Cascade) (N : ℕ → Network)
    (hc : Extraction C N) (hr : Reconstruction C) : GG C.μ (signed C) := by
  exact (cascade_properties hc hr).2.2.1

/-- Theorem 1.1(h). Environment includes the uniform root. -/
theorem variance_root (C : Cascade) (N : ℕ → Network) (hd : diffuse N)
    (hc : Extraction C N) (hr : Reconstruction C) (hp : MomentTransfer C)
    (f : ℝ → ℝ) (hf : admissible C f) :
    Tendsto (fun m => envVar C.β (N m) f (uniform (N m))) atTop
      (𝓝 ((second C f - mean C f ^ 2) / 3)) := by
  exact variance_from_extraction hc hr hf

/-- Theorem 1.1(i). Variance over disorder alone at deterministic sites. -/
theorem variance_torus (C : Cascade) (hi : NetworkInputs C) (hr : Reconstruction C)
    (hp : MomentTransfer C) (ht : Translation C.β)
    (N : ℕ → Network) (L : ℕ → ℕ) (h : TorusFamily N L)
    (x : ∀ m, Site (N m)) (f : ℝ → ℝ) (hf : admissible C f) :
    Tendsto (fun m => envVar C.β (N m) f (atSite (N m) (x m))) atTop
      (𝓝 ((second C f - mean C f ^ 2) / 3)) := by
  exact torus_variance_reduced C N L h (hi N (torus_diffuse h)).1 hr x f hf

end SpinGlass

namespace SpinGlass.Vector

/-- Theorem 2.1(a). Uniqueness is on the cone of integrable paths. -/
theorem path_extension {k : ℕ} (S : Site k) (h : SiteAnalysis S) :
    ContinuousExtension S S.ψ ∧
    (∀ f, ContinuousExtension S f → ∀ q, Q1 q → f q = S.ψ q) ∧
    ∀ q z, Q1 q → Q1 z → |S.ψ z - S.ψ q| ≤ S.R^2 * normOne (z-q) := by
  exact Proofs.path_extension S h

/-- Theorem 2.1(b). Order and Lipschitz estimate for the slope. -/
theorem path_slope {k : ℕ} (S : Site k) (h : SiteAnalysis S) :
    (∀ q, Q2 q → Box S.second (S.p q)) ∧
    ∀ q z, Q2 q → Q2 z →
      normTwo (S.p z - S.p q) ≤ 2 * S.R^4 * normTwo (z-q) := by
  exact Proofs.path_slope S h

/-- Theorem 2.1(c). Identification on each interval of a step path. -/
theorem step_moment {k : ℕ} (S : Site k) (h : SiteAnalysis S) :
    ∀ q, Step q → ∀ s ∈ unitTime, S.p q s = S.moment q s := by
  exact Proofs.step_moment S h

/-- Theorem 2.1(d). The two supporting-plane inequalities. -/
theorem path_remainders {k : ℕ} (S : Site k) (h : SiteAnalysis S) :
    ∀ q z, Q2 q → Q2 z → 0 ≤ remAt S.ψ S.p q z ∧
      remAt S.ψ S.p q z ≤ S.R^4 * normTwo (z-q)^2 := by
  exact Proofs.path_remainders S h

/-- Theorem 2.1(d). Lower modulus on bounded paths with W the positive
semidefinite square root of the spin covariance. -/
theorem path_compression {k : ℕ} (S : Site k) (h : SiteAnalysis S) :
    ∀ q z, Q2 q → Q2 z → ∀ b, TraceBound q b → TraceBound z b →
    ∀ W : Mat k, W.PosSemidef → W * W = S.cov →
    0 < modulus S.R b ∧
    modulus S.R b * compressSq W (z-q) ≤ remAt S.ψ S.p q z := by
  exact Proofs.path_compression S h

/-- Theorem 2.1(e). Range and strict positivity on spin differences. -/
theorem covariance_span {k : ℕ} (S : Site k) :
    Set.range (fun v : Spin k => S.cov.mulVec v) =
      (Submodule.span ℝ {v | ∃ i j, v = S.spin i - S.spin j} : Set (Spin k)) ∧
    ∀ v ∈ Submodule.span ℝ {v | ∃ i j, v = S.spin i - S.spin j},
      v ≠ 0 → 0 < dotProduct v (S.cov.mulVec v) := by
  exact Proofs.covariance_span S

/-- Theorem 3.1(a). Limit and attained outer minimum. Infinite entropy
laws cannot attain a finite minimum. -/
theorem outer_minimum {k : ℕ} (F : Flow k) (e : Evolution F) :
    Outer F := by
  exact Proofs.outer_minimum F e

/-- Theorem 3.1(b). Fixed-law supremum of inner lower bounds. -/
theorem fixed_law {k : ℕ} (F : Flow k) (e : Evolution F) :
    ∀ ν, supported F.μ ν → Hopf F ν (F.solution ν) := by
  exact Proofs.fixed_law F e

/-- Proposition 3.2(a). The gradient, unique in symmetric L², and the
attained maximum over one square-integrable path. -/
theorem single_maximum {k : ℕ} (F : Flow k) (e : Evolution F)
    (ν : Law k) (hν : supported F.μ ν) (s : Selection F ν) :
    (∀ y, Q2 y → Box (secondLaw ν) (F.g ν y) ∧ IsSlope (F.φ ν) y (F.g ν y) ∧
      ∀ p, SymmetricL2 p → IsSlope (F.φ ν) y p →
        p =ᵐ[volume.restrict unitTime] F.g ν y) ∧
    MaxOver F ν (fun _ => True) := by
  exact Proofs.single_maximum F e ν hν s

/-- Proposition 3.2(b). A maximizing stationary pair. -/
theorem stationary_maximizer {k : ℕ} (F : Flow k) (e : Evolution F)
    (ν : Law k) (hν : supported F.μ ν) (s : Selection F ν) :
    ∃ y p, Q2 y ∧ Box (secondLaw ν) p ∧ y = F.shift p ∧ p = F.g ν y ∧
      F.trial ν y = F.solution ν := by
  exact Proofs.stationary_maximizer F e ν hν s

/-- Proposition 3.2(c). Either restriction preserves the maximum. -/
theorem restricted_maxima {k : ℕ} (F : Flow k) (e : Evolution F)
    (ν : Law k) (hν : supported F.μ ν) (s : Selection F ν) :
    MaxOver F ν (Fixed F ν) ∧ MaxOver F ν (Restricted F ν) ∧
      MaxOver F ν (fun y => Fixed F ν y ∧ Restricted F ν y) := by
  exact Proofs.restricted_maxima F e ν hν s

end SpinGlass.Vector

namespace SpinGlass

/-- Proposition 4.1. From fixed enriched comparison profiles for every
subset and slope, with the same class cover and errors. -/
theorem affine_pressure {k l K j : ℕ} (β P B η C : ℝ) (E : Alphabet k l K)
    (hP : 0 < P) (hB : β^2/4 * (E.R + P) ≤ B) (hK : 1 ≤ K) (hη : 0 < η)
    (N : ℕ → Network) (hd : diffuse N) (T : Fin j → ∀ m, Kernel (N m))
    (ha : ∀ i, Aux N (T i)) (start : ∀ m, Finset (Bins (N m)))
    (hb : ∃ M, ∀ m, ∀ u ∈ start m, few (N m) u M)
    (hl : small N (fun m => (start m).card))
    (profile : ∀ m, Finset (Config (N m) l) → (Site (N m) → Grid k K) → ℝ → ℝ)
    (hin : AffineCover β P B η E N T start
      (fun m A p => MinComparison (profile m A p)) C) :
    AffineCover β P B η E N T start (fun _ _ _ => AffineBound) C := by
  exact affine_pressure_proof β P B η C E hP hB hK hη N hd T ha start hb hl profile hin

/-- Proposition 5.1. The same positive coefficient for all networks
with the indicated uniform change-of-slope estimates. -/
theorem pair_pressure (β P : ℝ) (hβ : 1 < β) (g : Gain) (hc : g.c = β^2 / 4) :
    ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ → Network, diffuse N →
      ∀ T : ∀ m, Kernel (N m), Aux N T → ∀ b : ∀ m, Bins (N m),
      (∃ M, ∀ m, few (N m) (b m) M) → PairCover β P N T b (ShiftEstimate g) →
      PairCover β P N T b (PairBound a) := by
  exact pair_pressure_proof β P hβ g hc

/-- Lemma 5.2(a). The continued scalar moment above the support. -/
theorem scalar_extension (S : Scalar) (h : Heat S) :
    S.Γ S.Q = S.Q ∧ StrictMonoOn S.Γ (Set.Ici S.Q) ∧
    Tendsto S.Γ atTop (𝓝 1) ∧ ∀ t ≥ S.Q, 0 < deriv S.Γ t ∧ deriv S.Γ t ≤ 1 := by
  exact ⟨gamma_contact h,gamma_strict h,gamma_limit h,fun _ ht => gamma_derivative h ht⟩

/-- Lemma 5.2(b). Inverse on the half-open unit interval. -/
theorem scalar_inverse (S : Scalar) (h : Heat S) :
    ∃ t : ℝ → ℝ, (∀ v ∈ Set.Ico (0:ℝ) 1,
      0 ≤ t v ∧ S.Γ (t v) = v ∧ (∀ x ≥ 0, S.Γ x = v → x = t v) ∧
      0 ≤ t v - v ∧ (v ≤ S.Q → t v - v = 0)) ∧
    MonotoneOn (fun v => t v - v) (Set.Ico 0 1) := by
  exact inverse_excess S h

/-- Lemma 5.3(a). Support and both remainders, including the covariance modulus. -/
theorem pair_support (S : Scalar) (v : ℝ) (hv : |v| < 1) (t : ℝ → ℝ)
    (A : Vector.Site 2) (h : Split S v t A) :
    ∀ z, Vector.Q2 z →
      let y := splitPath S t v
      let r := A.ψ z - A.ψ y - Vector.pair (z - y) (slope S v)
      0 ≤ r ∧ r ≤ A.R^4 * Vector.normTwo (z-y)^2 ∧
      ∀ b, Vector.TraceBound y b → Vector.TraceBound z b →
      ∀ W : Vector.Mat 2, W.PosSemidef → W * W = A.cov →
        Vector.modulus A.R b * Vector.compressSq W (z-y) ≤ r := by
  -- The open interval enters the split-recursion input.
  intro z hz
  have hu := Vector.path_remainders A h.input _ _ h.admissible hz
  have hl := Vector.path_compression A h.input _ _ h.admissible hz
  unfold Vector.remAt at hu hl
  rw [h.moments] at hu hl
  exact ⟨hu.1,hu.2,fun b hy hb W hw he => (hl b hy hb W hw he).2⟩

/-- Lemma 5.3(b). Supporting intercept on the open interval. -/
theorem pair_intercept (S : Scalar) (v : ℝ) (hv : |v| < 1) (t : ℝ → ℝ)
    (A : Vector.Site 2) (h : Split S v t A) :
    A.ψ (splitPath S t v) - Vector.pair (slope S v) (splitPath S t v) =
      -2*S.P + S.c * matSq (secondPair v) - S.c * pathSq (slope S v) := by
  exact slope_intercept S v hv t A h

/-- Lemma 5.3(c). Both signs and both endpoints. -/
theorem pair_contraction (S : Scalar) (v w : ℝ) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    pathSq (slope S v - slope S w) ≤ matSq (secondPair v - secondPair w) ∧
    matSq (secondPair v - secondPair w) = 2*(v-w)^2 := by
  exact slope_contraction S v w hv hw

/-- Lemma 5.3(d). Exact norm, including the endpoints. -/
theorem pair_norm (S : Scalar) (v : ℝ) (hv : |v| ≤ 1) :
    pathSq (slope S v) = 2 * S.mass + 2*v^2 := by
  exact slope_norm S v hv

end SpinGlass
