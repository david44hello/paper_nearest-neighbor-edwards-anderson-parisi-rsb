-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffKernels
public import SpinGlass.Proofs.AffRow

/-! The objective of Section 4.4: the perturbed free energy with a penalty for the amplitudes,
as a function of time, paths and amplitudes, and its minimum. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff

/-- The monomials of degree at most `d` for the four pairs of observables. -/
def tests (d : ℕ) : Finset (Fin 4 × ℕ × ℕ) :=
  (Finset.univ ×ˢ Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter fun e => 1 ≤ e.2.1 + e.2.2

/-- Covariances on the tree of the monomials of the observables at all sites. -/
structure Perturb (N : Network) (c : FiniteLevels) {k : ℕ} (v : Fin k → Site N → Vec 2)
    (δ : Site N → Fin 4 × ℕ × ℕ → ℕ → Mat k) : Prop where
  psd : ∀ x e m, (δ x e m).PosSemidef
  diag : ∀ x e i, tot (δ x e) c.r i i ≤ 1
  cov : ∀ x e, 1 ≤ e.2.1 + e.2.2 → ∀ s s',
    treeCov c (δ x e) s s' = mono e.2.1 e.2.2 (pairOf N c v x e.1 s s')

theorem exists_perturb (N : Network) (c : FiniteLevels) (hc : 1 ≤ c.r) {k : ℕ}
    {v : Fin k → Site N → Vec 2} (hv : ∀ i x, v i x ∈ spinPairs) :
    ∃ δ, Perturb N c v δ := by
  have key : ∀ (x : Site N) (e : Fin 4 × ℕ × ℕ), ∃ δ : ℕ → Mat k,
      (∀ m, (δ m).PosSemidef) ∧ (∀ i, tot δ c.r i i ≤ 1) ∧
      (1 ≤ e.2.1 + e.2.2 → ∀ s s',
        treeCov c δ s s' = mono e.2.1 e.2.2 (pairOf N c v x e.1 s s')) := by
    intro x e
    by_cases he : 1 ≤ e.2.1 + e.2.2
    · obtain ⟨δ, h1, h2, h3⟩ := row_kernel N c hv x hc e.1 he
      exact ⟨δ, h1, h2, fun _ => h3⟩
    · exact ⟨fun _ => 0, fun _ => Matrix.PosSemidef.zero, fun i => by simp [tot],
        fun h => absurd h he⟩
  choose δ h1 h2 h3 using key
  exact ⟨δ, h1, h2, h3⟩

section
variable (N : Network) (c : FiniteLevels) {k : ℕ} (β : ℝ) (v : Fin k → Site N → Vec 2)
  (δ : Site N → Fin 4 × ℕ × ℕ → ℕ → Mat k) (T : Finset (Site N)) (d : ℕ)

/-- The covariances with the perturbation of amplitudes `Y`. -/
def fullQ (t : ℝ) (u : Site N → ℕ → Mat 2) (Y : Site N → Fin 4 × ℕ × ℕ → ℝ) (m : ℕ) : Mat k :=
  netQ N β v t u m + ∑ x ∈ T, ∑ e ∈ tests d, Y x e ^ 2 • δ x e m

/-- The admissible points. -/
def Dom (B s t : ℝ) (u : Site N → ℕ → Mat 2) (Y : Site N → Fin 4 × ℕ × ℕ → ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ (∀ x, Steps c.r (B * (1 - t)) (u x)) ∧
    ∀ x ∈ T, ∀ e ∈ tests d, s / 2 ≤ Y x e ∧ Y x e ≤ 3 * s / 2

/-- The objective, multiplied by the number of sites. -/
def objective (p : Site N → ℕ → Mat 2) (τ s t : ℝ) (u : Site N → ℕ → Mat 2)
    (Y : Site N → Fin 4 × ℕ × ℕ → ℝ) : ℝ :=
  -Phi c (fullQ N β v δ T d t u Y) + 16 * ∑ x ∈ T, ∑ e ∈ tests d, (Y x e - s) ^ 2 -
    N.n * stepForm N c p u - t * N.n * (β ^ 2 / 4 * stepForm N c p p - τ)

/-- A minimum of the objective. -/
def IsBest (p : Site N → ℕ → Mat 2) (B τ s t : ℝ) (u : Site N → ℕ → Mat 2)
    (Y : Site N → Fin 4 × ℕ × ℕ → ℝ) : Prop :=
  Dom N c T d B s t u Y ∧ ∀ t' u' Y', Dom N c T d B s t' u' Y' →
    objective N c β v δ T d p τ s t u Y ≤ objective N c β v δ T d p τ s t' u' Y'

/-- `H(U^*)` for two states of the enriched system. -/
def meetForm (s s' : Joint c k) : ℝ := β ^ 2 / 4 * avg N fun x =>
  if (c.meet s.1 s'.1 : ℕ) = 0 then 0 else
    dotM (ovl N v s.2 s'.2 x) (actM N (ovl N v s.2 s'.2) x)

end
end SpinGlass.Aff
