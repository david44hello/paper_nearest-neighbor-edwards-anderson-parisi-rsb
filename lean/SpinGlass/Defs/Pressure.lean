-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Network
public import SpinGlass.Defs.Vector

/-! Restricted pressures, deterministic covers and the analytic estimates
needed for the comparison and the change of slope. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace SpinGlass

abbrev Bins (N : Network) := Site N → ℕ

def refines {N : Network} (u v : Bins N) := ∀ x y, u x = u y → v x = v y

def project (N : Network) (u : Bins N) (v : Site N → ℝ) (x : Site N) :=
  (∑ y, if u y = u x then v y else 0) /
    ((Finset.univ.filter (fun y => u y = u x)).card : ℝ)

def small (N : ℕ → Network) (count : ℕ → ℕ) :=
  Tendsto (fun m => Real.log ((count m : ℝ) + 1) / (N m).n) atTop (𝓝 0)

def few (N : Network) (u : Bins N) (M : ℕ) :=
  (Finset.univ.image u).card ≤ M

abbrev Kernel (N : Network) := Site N → Site N → ℝ

def Aux (N : ℕ → Network) (A : ∀ m, Kernel (N m)) :=
  (∀ m x y, 0 ≤ A m x y ∧ A m x y = A m y x) ∧ (∀ m x, ∑ y, A m x y = 1) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ x y, A m x y ≤ ε

def matchesProfile (N : Network) (A : Kernel N) (z : Site N → ℝ) (ε : ℝ) :=
  Real.sqrt (sq N (fun x => ∑ y, A x y * z y)) ≤ ε

structure Alphabet (k l K : ℕ) where
  spin : Fin l → Vector.Spin k
  injective : Function.Injective spin
  weight : Fin l → ℝ
  positive : ∀ i, 0 < weight i
  R : ℝ
  radius : IsGreatest (Set.range fun i => ∑ j, (spin i j)^2) R
  /-- Constrained grid recursion, including the field supremum, is an input. -/
  ψ : (Fin l → ℝ) → (Fin (K+1) → Vector.Mat k) → ℝ

abbrev Grid (k K : ℕ) := Fin (K+1) → Vector.Mat k
abbrev Config (N : Network) (l : ℕ) := Site N → Fin l

variable {k l K : ℕ}

def gridBox (P : ℝ) (p : Grid k K) :=
  p 0 = 0 ∧ (∀ j, (p j).PosSemidef ∧ (P • (1 : Vector.Mat k) - p j).PosSemidef) ∧
    ∀ i j, i ≤ j → (p j - p i).PosSemidef

def bracket (p q : Grid k K) :=
  (∑ i, Vector.dotM (p i) (q i)) / ((K : ℝ) + 1)

def quadratic (β : ℝ) (N : Network) (p : Site N → Grid k K) :=
  β^2 / 4 * avg N (fun x => ∑ y, N.S x y * bracket (p x) (p y))

def symbol (N : Network) (σ : Config N l) (a : Fin l) (x : Site N) : ℝ :=
  if σ x = a then 1 else 0

def empirical (N : Network) (u : Bins N) (σ : Config N l) (x : Site N) (a : Fin l) :=
  project N u (symbol N σ a) x

def corrected (β : ℝ) (E : Alphabet k l K) (N : Network)
    (A : Finset (Config N l)) : ℝ :=
  -(∫ g, Real.log (∑ σ ∈ A, (∏ x, E.weight (σ x)) * Real.exp
    (∑ x, ∑ y, let d := ∑ i, E.spin (σ x) i * E.spin (σ y) i; Real.sqrt (β^2/2) * Real.sqrt (N.S x y) * g (x,y) * d -
                  β^2/4 * N.S x y * d^2)) ∂noiseLaw N) / N.n

def siteInf (E : Alphabet k l K) (B : ℝ) (ν : Fin l → ℝ) (p : Grid k K) :=
  sInf {r | ∃ q, gridBox B q ∧ r = E.ψ ν q - bracket p q}

/-- The reduced profile is the minimum of the penalized, tilted enriched
functional at fixed time, before the linear time penalty. The small backward
comparison is an analytic input from the feasible first variation. -/
def MinComparison (profile : ℝ → ℝ) (F H initial error : ℝ) :=
  ContinuousOn profile (Set.Icc 0 1) ∧
    initial ≤ profile 0 ∧ profile 1 ≤ F ∧
    ∀ t ∈ Set.Ioc (0:ℝ) 1, ∃ Hr Ft cross : ℝ,
      Hr - Ft ≤ error ∧ cross = Hr - H ∧
      ∀ δ : ℝ, 0 < δ → ∃ s ∈ Set.Ico (0:ℝ) t,
        profile s - profile t ≤ (t-s) * (-Ft + cross + δ)

def AffineCover (β P B η : ℝ) (E : Alphabet k l K) (N : ℕ → Network)
    {j : ℕ} (T : Fin j → ∀ m, Kernel (N m)) (start : ∀ m, Finset (Bins (N m)))
    (cmp : ∀ m, Finset (Config (N m) l) → (Site (N m) → Grid k K) → ℝ → ℝ → ℝ → ℝ → Prop) (C : ℝ) :=
  ∃ (M : ℕ) (count : ℕ → ℕ) (err : ℕ → ℝ), small N count ∧
    Tendsto err atTop (𝓝 0) ∧ ∀ m, ∀ b ∈ start m,
    ∃ (classes : Fin (count m) → Finset (Config (N m) l))
      (u : Fin (count m) → Bins (N m)) (ν : Fin (count m) → Site (N m) → Fin l → ℝ),
    (∀ σ, ∃ i, σ ∈ classes i) ∧ ∀ i, few (N m) (u i) M ∧ refines (u i) b ∧
    (∀ σ ∈ classes i, empirical (N m) (u i) σ = ν i ∧ ∀ a,
      let z := fun x => symbol (N m) σ a x - ν i x a
      matchesProfile (N m) (N m).S z η ∧ ∀ r, matchesProfile (N m) (T r m) z η) ∧
    ∀ A : Finset (Config (N m) l), A.Nonempty → A ⊆ classes i →
    ∀ p : Site (N m) → Grid k K, (∀ x, gridBox P (p x)) →
      (∀ x, BddBelow {r | ∃ q, gridBox B q ∧ r = E.ψ (ν i x) q - bracket (p x) q}) ∧
      cmp m A p (corrected β E (N m) A) (quadratic β (N m) p)
        (avg (N m) fun x => siteInf E B (ν i x) (p x))
        (C / Real.sqrt (K+1 : ℝ) + η + err m)

def AffineBound (F H initial error : ℝ) := H + initial - error ≤ F

abbrev PairSpin (N : Network) := Spin N × Spin N

def productSpin (N : Network) (σ : PairSpin N) (x : Site N) :=
  signVal (σ.1 x) * signVal (σ.2 x)

def pressure (β : ℝ) (N : Network) (A : Finset (PairSpin N)) :=
  (∫ g, Real.log (∑ σ ∈ A, Real.exp (energy β N g σ.1 + energy β N g σ.2))
    ∂noiseLaw N) / N.n

def residual (N : Network) (r : Site N → ℝ) := sq N (fun x => r x - smooth N r x)

/-- Good-site slope gain, bad-site intercept gain and the omitted-site cost.
All constants below are uniform over the system size. -/
structure Gain where
  η : ℝ
  c : ℝ
  ε : ℝ
  threshold : ℝ
  penalty : ℝ
  tail : ℝ
  pos : 0 < η ∧ 0 < c ∧ 0 < ε
  smallTail : 2 * ε * tail ≤ η
  smallCost : penalty * ε ≤ c

def ShiftEstimate (g : Gain) (N : Network) (r : Site N → ℝ) (p P err : ℝ) :=
  let ρ := avg N fun x => if g.threshold < |r x| then (1:ℝ) else 0
  let W := avg N fun x => if g.threshold < |r x| then 0 else (r x - smooth N r x)^2
  (∀ x, |r x| ≤ 1) ∧ ∀ e : ℝ, 0 < e → e ≤ g.ε →
    -2 * P + g.η * ρ + e * (2 * g.c * W - g.tail * ρ) -
      g.penalty * e^2 * W ≤ -p + err

def PairBound (a : ℝ) (N : Network) (r : Site N → ℝ) (p P err : ℝ) :=
  p ≤ 2 * P - a * residual N r + err

def PairCover (β P : ℝ) (N : ℕ → Network) (T : ∀ m, Kernel (N m))
    (b : ∀ m, Bins (N m)) (cmp : ∀ N : Network, (Site N → ℝ) → ℝ → ℝ → ℝ → Prop) :=
  ∃ (count : ℕ → ℕ) (err : ℕ → ℝ), small N count ∧
    Tendsto err atTop (𝓝 0) ∧ ∀ m,
    ∃ (classes : Fin (count m) → Finset (PairSpin (N m)))
      (u : Fin (count m) → Bins (N m)) (r : Fin (count m) → Site (N m) → ℝ),
    (∀ σ, ∃ i, σ ∈ classes i) ∧ ∀ i, refines (u i) (b m) ∧
    (∀ σ ∈ classes i, r i = project (N m) (u i) (productSpin (N m) σ) ∧
      let z := fun x => productSpin (N m) σ x - r i x
      project (N m) (b m) z = 0 ∧ matchesProfile (N m) (N m).S z (err m) ∧
      matchesProfile (N m) (T m) z (err m)) ∧
    ∀ A : Finset (PairSpin (N m)), A.Nonempty → A ⊆ classes i →
      cmp (N m) (r i) (pressure β (N m) A) P (err m)

end SpinGlass
