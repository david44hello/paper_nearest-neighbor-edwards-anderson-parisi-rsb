-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.NetDefs
public import SpinGlass.Proofs.Regular

/-! Working definitions for Sections 6.1 to 6.3: other kernels on the same sites, the kernel
that averages over the bins of a partition, pressures with a tilt, annealed Gibbs means. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace SpinGlass

/-! ### Kernels -/

/-- The same sites with another kernel. -/
abbrev Network.withKernel (N : Network) (T : Site N → Site N → ℝ) (hT : IsKernel T) : Network where
  n := N.n
  positive := N.positive
  S := T
  nonneg := hT.nonneg
  symm := hT.symm
  row := hT.row

section bins
variable {n M : ℕ}

/-- The number of sites in the bin of `x`. -/
def binCard (part : Fin n → Fin M) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun y => part y = part x).card

/-- The average over the bin of `x`. -/
def binKernel (part : Fin n → Fin M) (x y : Fin n) : ℝ :=
  if part x = part y then 1 / (binCard part x : ℝ) else 0

theorem binCard_pos (part : Fin n → Fin M) (x : Fin n) : 0 < binCard part x :=
  Finset.card_pos.mpr ⟨x, by simp⟩

theorem binCard_congr {part : Fin n → Fin M} {x y : Fin n} (h : part x = part y) :
    binCard part x = binCard part y := by unfold binCard; rw [h]

theorem binKernel_isKernel (part : Fin n → Fin M) : IsKernel (binKernel part) where
  nonneg x y := by unfold binKernel; split_ifs <;> positivity
  symm x y := by
    unfold binKernel
    by_cases h : part x = part y
    · rw [ite_eq_left h, ite_eq_left h.symm, binCard_congr h]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
  row x := by
    unfold binKernel
    have hc : (binCard part x : ℝ) ≠ 0 := by exact_mod_cast (binCard_pos part x).ne'
    have hf : (Finset.univ.filter fun y => part x = part y) =
        Finset.univ.filter fun y => part y = part x := by
      ext y; simp [eq_comm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hf]
    exact mul_one_div_cancel hc

end bins

/-- The independent mean-field systems on the bins of a partition. -/
abbrev binNet (N : Network) {M : ℕ} (part : Site N → Fin M) : Network :=
  N.withKernel (binKernel part) (binKernel_isKernel part)

/-- The mass of the edges between different bins. -/
def cut (N : Network) {M : ℕ} (part : Site N → Fin M) : ℝ :=
  avg N fun x => ∑ y, if part x = part y then 0 else N.S x y

/-- `t` cut off to the unit interval. -/
def unitClamp (t : ℝ) : ℝ := max 0 (min 1 t)

theorem unitClamp_nonneg (t : ℝ) : 0 ≤ unitClamp t := le_max_left _ _
theorem unitClamp_le_one (t : ℝ) : unitClamp t ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem clamp_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : unitClamp t = t := by
  unfold unitClamp; rw [min_eq_right ht.2, max_eq_right ht.1]

/-- `(1 - t) S + t T`. -/
def mixKernel {n : ℕ} (S T : Fin n → Fin n → ℝ) (t : ℝ) (x y : Fin n) : ℝ :=
  (1 - unitClamp t) * S x y + unitClamp t * T x y

theorem mixKernel_isKernel {n : ℕ} {S T : Fin n → Fin n → ℝ} (hS : IsKernel S) (hT : IsKernel T)
    (t : ℝ) : IsKernel (mixKernel S T t) where
  nonneg x y := add_nonneg (mul_nonneg (sub_nonneg.mpr (unitClamp_le_one t)) (hS.nonneg x y))
    (mul_nonneg (unitClamp_nonneg t) (hT.nonneg x y))
  symm x y := by unfold mixKernel; rw [hS.symm, hT.symm]
  row x := by
    unfold mixKernel
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS.row, hT.row]; ring

/-- The network with the kernel `(1 - t) S + t T`. -/
abbrev mixNet (N : Network) {T : Site N → Site N → ℝ} (hT : IsKernel T) (t : ℝ) : Network :=
  N.withKernel (mixKernel N.S T t) (mixKernel_isKernel N.isKernel hT t)

/-- `(v, T v)_n`. -/
def quad (N : Network) (T : Site N → Site N → ℝ) (v : Site N → ℝ) : ℝ :=
  avg N fun x => v x * act T v x

/-- `h(v) = (v, (T - S) v)_n`. -/
def gapForm (N : Network) (T : Site N → Site N → ℝ) (v : Site N → ℝ) : ℝ :=
  quad N T v - quad N N.S v

/-- `σ_x τ_x`. -/
def spinProd (N : Network) (σ τ : Spin N) (x : Site N) : ℝ := signVal (σ x) * signVal (τ x)

/-- The mean of `(R_x - R_y)²` along a directed edge, with `R = S v`. -/
def edgeSq (N : Network) (v : Site N → ℝ) : ℝ :=
  avg N fun x => ∑ y, N.S x y * (act N.S v x - act N.S v y) ^ 2

/-! ### Gibbs means -/

section gibbs
variable {I : Type} [Fintype I]

/-- The product of the exponential weights of the replicas. -/
def boltz (β : ℝ) (N : Network) (g : Noise N) (σ : I → Spin N) : ℝ :=
  Real.exp (∑ a, energy β N g (σ a))

/-- The product Gibbs weight of the replicas in one disorder. -/
def gibbsN (β : ℝ) (N : Network) (g : Noise N) (σ : I → Spin N) : ℝ := ∏ a, gibbs β N g (σ a)

/-- `𝔼 ⟨f⟩` for the product Gibbs measure. -/
def annMean [DecidableEq I] (β : ℝ) (N : Network) (f : (I → Spin N) → ℝ) : ℝ :=
  ∫ g, ∑ σ, gibbsN β N g σ * f σ ∂noiseLaw N

/-- `𝔼 G^{⊗I}(A)`. -/
def annProb [DecidableEq I] (β : ℝ) (N : Network) (A : Set (I → Spin N)) : ℝ :=
  annMean β N (A.indicator fun _ => 1)

/-- `n⁻¹ 𝔼 log ∑_{σ ∈ A} exp (V σ + ∑ H(σ^a))`. -/
def press (β : ℝ) (N : Network) (A : Finset (I → Spin N)) (V : (I → Spin N) → ℝ) : ℝ :=
  (∫ g, Real.log (∑ σ ∈ A, Real.exp (V σ + ∑ a, energy β N g (σ a))) ∂noiseLaw N) / N.n

/-- `𝔼 ⟨f(σ,τ)⟩` for two independent samples from the product Gibbs measure restricted
to `A`, in the same disorder. -/
def resMean (β : ℝ) (N : Network) (A : Finset (I → Spin N))
    (f : (I → Spin N) → (I → Spin N) → ℝ) : ℝ :=
  ∫ g, (∑ σ ∈ A, ∑ τ ∈ A, boltz β N g σ * boltz β N g τ * f σ τ) /
    (∑ σ ∈ A, boltz β N g σ) ^ 2 ∂noiseLaw N

end gibbs

theorem pressureOn_eq (β : ℝ) (N : Network) {k : ℕ} (A : Finset (Fin k → Spin N)) :
    pressureOn β N A = press β N A 0 := by
  simp [pressureOn, press]

/-! ### Log-sums of linear Gaussian energies -/

section logsum
variable {C E : Type} [Fintype E]

/-- The weight of `c`, with energy `b c + ∑ s_c,e g_e`. -/
def wt (s : C → E → ℝ) (b : C → ℝ) (g : E → ℝ) (c : C) : ℝ := Real.exp (b c + ∑ e, s c e * g e)

def logSum (A : Finset C) (s : C → E → ℝ) (b : C → ℝ) (g : E → ℝ) : ℝ :=
  Real.log (∑ c ∈ A, wt s b g c)

/-- The mean of `f` under the normalized weights on `A`. -/
def tilt (A : Finset C) (s : C → E → ℝ) (b : C → ℝ) (f : C → ℝ) (g : E → ℝ) : ℝ :=
  (∑ c ∈ A, wt s b g c * f c) / ∑ c ∈ A, wt s b g c

/-- The mean of `f` under two independent samples. -/
def tilt2 (A : Finset C) (s : C → E → ℝ) (b : C → ℝ) (f : C → C → ℝ) (g : E → ℝ) : ℝ :=
  (∑ c ∈ A, ∑ d ∈ A, wt s b g c * wt s b g d * f c d) / (∑ c ∈ A, wt s b g c) ^ 2

end logsum

end SpinGlass
