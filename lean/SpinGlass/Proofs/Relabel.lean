-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Replicas
public import SpinGlass.Proofs.WalkTests
public import SpinGlass.Proofs.Moments

/-! Site symmetries of the actual Gibbs law. The independent bond
coordinates are permuted as unordered pairs, respecting the chosen
upper-triangular orientation in the Hamiltonian. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace SpinGlass
variable {N : Network} {k : ℕ}

def orient (e : Equiv.Perm (Site N)) (p : Site N × Site N) : Site N × Site N :=
  if p.1 < p.2 ↔ e p.1 < e p.2 then (e p.1,e p.2) else (e p.2,e p.1)

theorem orient_inv (e : Equiv.Perm (Site N)) (p : Site N × Site N) :
    orient e.symm (orient e p) = p := by
  obtain ⟨x,y⟩ := p
  by_cases h : x = y
  · subst y
    simp [orient]
  have hne := e.injective.ne h
  rcases lt_or_gt_of_ne h with h | h <;> rcases lt_or_gt_of_ne hne with he | he <;>
    simp [orient,h,he,h.not_gt,he.not_gt]

def pairsPerm (e : Equiv.Perm (Site N)) : Equiv.Perm (Site N × Site N) where
  toFun := orient e
  invFun := orient e.symm
  left_inv := orient_inv e
  right_inv := orient_inv e.symm

def pullNoise (e : Equiv.Perm (Site N)) (g : Noise N) : Noise N :=
  fun p => g (orient e p)

theorem noise_invariant (e : Equiv.Perm (Site N)) (F : Noise N → ℝ) :
    (∫ g, F (pullNoise e g) ∂noiseLaw N) = ∫ g, F g ∂noiseLaw N := by
  let f := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (pairsPerm e)
  have hp : MeasurePreserving f (noiseLaw N) (noiseLaw N) :=
    measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) (pairsPerm e)
  have inv (g : Noise N) : pullNoise e (f g) = g := by
    funext p
    change f g (pairsPerm e p) = g p
    exact congrFun (Equiv.symm_apply_apply (Equiv.piCongrLeft (fun _ => ℝ) (pairsPerm e)) g) p
  have eq := hp.integral_comp' (fun g => F (pullNoise e g))
  simp_rw [inv] at eq
  exact eq.symm

def relabel (e : Equiv.Perm (Site N)) : Equiv.Perm (Spin N) where
  toFun σ x := σ (e x)
  invFun σ x := σ (e.symm x)
  left_inv σ := by funext x; simp
  right_inv σ := by funext x; simp

def relabelAll (e : Equiv.Perm (Site N)) (k : ℕ) : Equiv.Perm (Replicas N k) where
  toFun σ i := relabel e (σ i)
  invFun σ i := (relabel e).symm (σ i)
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

def bond (N : Network) (g : Noise N) (σ : Spin N) (p : Site N × Site N) : ℝ :=
  if p.1 < p.2 then Real.sqrt (N.S p.1 p.2) * g p * signVal (σ p.1) * signVal (σ p.2)
  else 0

theorem energy_eq (β : ℝ) (N : Network) (g : Noise N) (σ : Spin N) :
    energy β N g σ = β * ∑ p, bond N g σ p := by
  rw [Fintype.sum_prod_type]
  rfl

variable (e : Equiv.Perm (Site N)) (he : ∀ x y, N.S (e x) (e y) = N.S x y)
include he

theorem bond_eq (g : Noise N) (σ : Spin N) (p : Site N × Site N) :
    bond N (pullNoise e g) (relabel e σ) p = bond N g σ (orient e p) := by
  obtain ⟨x,y⟩ := p
  by_cases hx : x = y
  · subst y
    simp [bond]
    simp [orient]
  have hne := e.injective.ne hx
  have hs : N.S (e y) (e x) = N.S x y := (he _ _).trans (N.symm _ _)
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hne with ht | ht <;>
    simp [bond,orient,pullNoise,relabel,h,ht,h.not_gt,ht.not_gt,hs,he]
  ring

theorem energy_invariant (β : ℝ) (g : Noise N) (σ : Spin N) :
    energy β N (pullNoise e g) (relabel e σ) = energy β N g σ := by
  rw [energy_eq,energy_eq,← Equiv.sum_comp (pairsPerm e) (bond N g σ)]
  exact congrArg (β * ·) (Finset.sum_congr rfl fun p _ => bond_eq e he g σ p)

theorem gibbs_invariant (β : ℝ) (g : Noise N) (σ : Spin N) :
    gibbs β N (pullNoise e g) (relabel e σ) = gibbs β N g σ := by
  unfold gibbs
  rw [energy_invariant e he,← Equiv.sum_comp (relabel e)
    (fun τ => Real.exp (energy β N (pullNoise e g) τ))]
  simp_rw [energy_invariant e he]

theorem overlap_invariant (x : Site N) (σ τ : Spin N) :
    overlap N x (relabel e σ) (relabel e τ) = overlap N (e x) σ τ := by
  unfold overlap smooth
  dsimp only
  rw [← Equiv.sum_comp e (fun y => N.S (e x) y * (signVal (σ y) * signVal (τ y)))]
  simp only [he]
  rfl

theorem mass_invariant (β : ℝ) (σ : Replicas N k) :
    repMass β N (relabelAll e k σ) = repMass β N σ := by
  unfold repMass
  rw [← noise_invariant e (jointWeight β N (relabelAll e k σ))]
  apply integral_congr_ae
  filter_upwards with g
  exact prod_congr rfl fun i _ => gibbs_invariant e he β g (σ i)

theorem one_invariant (β : ℝ) (x : Site N) (F : Block k → ℝ) :
    oneTest β N x F = oneTest β N (e x) F := by
  have one (y : Site N) : oneTest β N y F =
      sample β N (fun σ => F (localBlock N y σ)) := (sample_eq _ _).symm
  rw [one,one]
  unfold sample
  dsimp only
  rw [← Equiv.sum_comp (relabelAll e k) (fun σ => repMass β N σ * F (localBlock N x σ))]
  refine sum_congr rfl fun σ _ => ?_
  rw [mass_invariant e he]
  have eq : localBlock N x (relabelAll e k σ) = localBlock N (e x) σ := by
    funext i j
    simp only [localBlock,show relabelAll e k σ = fun i => relabel e (σ i) from rfl,
      overlap_invariant e he]
  rw [eq]

theorem cond_invariant (β : ℝ) (x : Site N) (g : Noise N) (f : ℝ → ℝ) :
    condMean β N f x (pullNoise e g) = condMean β N f (e x) g := by
  unfold condMean
  rw [← Equiv.sum_comp (relabel e)]
  apply sum_congr rfl
  intro σ _
  rw [← Equiv.sum_comp (relabel e)]
  simp only [gibbs_invariant e he,overlap_invariant e he]

end SpinGlass
