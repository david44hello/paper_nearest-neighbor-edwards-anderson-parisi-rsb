-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.PairGap
public import SpinGlass.Proofs.MomLimit
public import SpinGlass.Proofs.MomKernel

/-! Section 6.2: exponentially small sets under the independent systems on the bins stay
exponentially small under the original measure. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable {β : ℝ} {μ : ProbabilityMeasure Level}

theorem binKernel_le {n M : ℕ} (part : Fin n → Fin M) {L : ℕ} (hL : 0 < L)
    (h : ∀ x, L ≤ binCard part x) (x y : Fin n) : binKernel part x y ≤ 1 / (L : ℝ) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold binKernel
  split_ifs
  · exact one_div_le_one_div_of_le hL' (by exact_mod_cast h x)
  · positivity

theorem mixKernel_le {n : ℕ} {S T : Fin n → Fin n → ℝ} {b : ℝ} (hS : ∀ x y, S x y ≤ b)
    (hT : ∀ x y, T x y ≤ b) (t : ℝ) (x y : Fin n) : mixKernel S T t x y ≤ b := by
  unfold mixKernel
  have h1 := mul_le_mul_of_nonneg_left (hS x y) (sub_nonneg.mpr (unitClamp_le_one t))
  have h2 := mul_le_mul_of_nonneg_left (hT x y) (unitClamp_nonneg t)
  linarith

theorem press_congr {I : Type} [Fintype I] [DecidableEq I] (β : ℝ) (N : Network)
    {T T' : Site N → Site N → ℝ} (hT : IsKernel T) (hT' : IsKernel T') (h : T = T')
    (A : Finset (I → Spin N)) (V : (I → Spin N) → ℝ) :
    press β (N.withKernel T hT) A V = press β (N.withKernel T' hT') A V := by
  subst h; rfl

/-- The form of `Π` on a profile of a pair class is that of the pair. -/
theorem quad_bin_congr (N : Network) {M : ℕ} (part : Site N → Fin M) {z r : Site N → ℝ}
    (h : ∀ j, ∑ x ∈ Finset.univ.filter (fun x => part x = j), (z x - r x) = 0) :
    quad N (binKernel part) z = quad N (binKernel part) r := by
  have key : ∀ v : Site N → ℝ, quad N (binKernel part) v =
      avg N fun x => act (binKernel part) v x * act (binKernel part) v x := by
    intro v
    unfold quad
    rw [← act_symm N (binKernel_isKernel part).symm v (act (binKernel part) v)]
    simp only [bin_proj]
  rw [key, key]
  simp only [bin_act_congr N part h]

theorem gap_class (N : Network) {M : ℕ} (part : Site N → Fin M) {z r : Site N → ℝ}
    (hz : ∀ x, |z x| ≤ 1) (hr : ∀ x, |r x| ≤ 1) {ε : ℝ}
    (h : ∀ j, ∑ x ∈ Finset.univ.filter (fun x => part x = j), (z x - r x) = 0)
    (hε : sqNorm N (act N.S fun x => z x - r x) ≤ ε) (t : ℝ) :
    gapForm N (binKernel part) z ≤
      sqNorm N (fun x => r x - act (mixKernel N.S (binKernel part) t) r x) + 22 * cut N part +
        2 * Real.sqrt ε := by
  have h1 := mode_bound N part hr t
  have h2 := (abs_le.mp (quad_close N N.isKernel hz hr)).1
  have h3 := Real.sqrt_le_sqrt hε
  have h4 := quad_bin_congr N part h
  unfold gapForm at *
  linarith

theorem gap_abs (N : Network) (T : Site N → Site N → ℝ) {z : Site N → ℝ} (hz : ∀ x, |z x| ≤ 1) :
    |gapForm N T z| ≤ avg N fun x => |act T z x - act N.S z x| := by
  have h : gapForm N T z = avg N fun x => z x * (act T z x - act N.S z x) := by
    unfold gapForm quad
    rw [← avg_sub]
    congr 1; funext x; ring
  rw [h]
  refine (abs_avg_le N _).trans (avg_mono N fun x => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hz x)

/-- (6.6): the pressure of all pairs with the tilt by the form of `Π - S`. -/
theorem tilt_pressure (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ (M : ℕ) (ε : ℝ), 0 < ε → ∃ (L : ℕ) (b e : ℝ), 0 < b ∧ 0 < e ∧
      ∀ N : Network, (∀ x y, N.S x y ≤ b) → ∀ part : Site N → Fin M,
        (∀ x, L ≤ binCard part x) → cut N part ≤ e → ∀ t : ℝ,
          press β (mixNet N (binKernel_isKernel part) t) Finset.univ (fun ρ : Fin 2 → Spin N =>
            N.n * (a * gapForm N (binKernel part) (spinProd N (ρ 0) (ρ 1)))) ≤
              2 * parisi β μ + ε := by
  obtain ⟨a, ha, hgap⟩ := pair_gap C hβ hμ
  refine ⟨a, ha, fun M ε hε => ?_⟩
  set c : ℝ := 2 + 2 * a + 8 * β ^ 2 with hc
  have hcpos : 0 < c := by positivity
  set s : ℝ := min 1 (ε / (2 * c)) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsc : s * c ≤ ε / 2 := by
    calc s * c ≤ ε / (2 * c) * c := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp
  obtain ⟨b, hb, h⟩ := hgap M (s ^ 2) (by positivity)
  set L : ℕ := ⌈1 / b⌉₊ + 1
  have hL : 1 / (L : ℝ) ≤ b := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 / b ≤ (L : ℝ) := (Nat.le_ceil _).trans (by simp [L])
    rw [div_le_iff₀ hb] at h1
    linarith
  refine ⟨L, b, ε / (44 * a), hb, by positivity, fun N hN part hpart hcut t => ?_⟩
  set Nt := mixNet N (binKernel_isKernel part) t
  have hNt : ∀ x y, Nt.S x y ≤ b := fun x y =>
    mixKernel_le hN (fun x y => (binKernel_le part (Nat.succ_pos _) hpart x y).trans hL) t x y
  obtain ⟨ι, _, cls, r, hcard, hcov, hcls⟩ := h Nt hNt N.S N.isKernel hN part
  have hsq : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hs0.le
  have hQ : ∀ i, (cls i).Nonempty → press β Nt (cls i) (fun ρ : Fin 2 → Spin N =>
      N.n * (a * gapForm N (binKernel part) (spinProd N (ρ 0) (ρ 1)))) ≤
        2 * parisi β μ + s ^ 2 + a * (22 * cut N part + 2 * s) := by
    intro i hi
    obtain ⟨hr, hσ, hp⟩ := hcls i
    have h1 := hp (cls i) subset_rfl hi
    rw [pressureOn_eq] at h1
    set w := sqNorm N (fun x => r i x - act (mixKernel N.S (binKernel part) t) (r i) x)
    have h2 := press_mono_tilt β Nt hi
      (V := fun ρ : Fin 2 → Spin N => N.n * (a * gapForm N (binKernel part) (spinProd N (ρ 0) (ρ 1))))
      (c := a * (w + 22 * cut N part + 2 * s)) (fun σ hs' => by
        obtain ⟨h3, -, h5⟩ := hσ σ hs'
        have h6 := gap_class N part (z := spinProd N (σ 0) (σ 1)) (r := r i)
          (fun x => (abs_spinProd N _ _ x).le) hr h3 h5 t
        rw [hsq] at h6
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 ha.le) (Nat.cast_nonneg _))
    have h7 : press β Nt (cls i) 0 ≤ 2 * parisi β μ - a * w + s ^ 2 := h1
    linarith
  have h1 := press_cover β Nt (fun ρ : Fin 2 → Spin N =>
      N.n * (a * gapForm N (binKernel part) (spinProd N (ρ 0) (ρ 1)))) cls hcov hs0 hs1 hcard hQ
  refine h1.trans ?_
  have h2 : a * (22 * cut N part) ≤ ε / 2 := by
    calc a * (22 * cut N part) ≤ a * (22 * (ε / (44 * a))) := by gcongr
      _ = ε / 2 := by field_simp; ring
  have h3 : s ^ 2 / s = s := by field_simp
  have h4 : s ^ 2 ≤ s := by nlinarith
  have h5 : (Fintype.card (Fin 2) : ℝ) ^ 2 = 4 := by simp; norm_num
  rw [h3, h5]
  have h6 : s * c = 2 * s + 2 * a * s + 8 * β ^ 2 * s := by rw [hc]; ring
  nlinarith

/-! ### Rules for the restricted mean -/

section res
variable {I : Type} [Fintype I] [DecidableEq I] {N : Network} {A : Finset (I → Spin N)}

theorem res_integrable (β : ℝ) (hA : A.Nonempty) (f : (I → Spin N) → (I → Spin N) → ℝ) :
    Integrable (fun g => (∑ σ ∈ A, ∑ τ ∈ A, boltz β N g σ * boltz β N g τ * f σ τ) /
      (∑ σ ∈ A, boltz β N g σ) ^ 2) (noiseLaw N) := by
  have hpos : ∀ g, 0 < ∑ σ ∈ A, boltz β N g σ :=
    fun g => Finset.sum_pos (fun _ _ => Real.exp_pos _) hA
  have hcb : ∀ σ : I → Spin N, Continuous fun g : Noise N => boltz β N g σ := fun σ =>
    Real.continuous_exp.comp (continuous_finsetSum _ fun a _ => continuous_energy β N (σ a))
  refine (integrable_const (∑ σ ∈ A, ∑ τ ∈ A, |f σ τ|)).mono' ?_ (Eventually.of_forall fun g => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine Continuous.div ?_ ?_ fun g => (pow_pos (hpos g) 2).ne'
    · exact continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun τ _ =>
        ((hcb σ).mul (hcb τ)).mul continuous_const
    · exact (continuous_finsetSum _ fun σ _ => hcb σ).pow 2
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hpos g) 2), div_le_iff₀ (pow_pos (hpos g) 2),
      Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ hσ => ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ hτ => ?_)
    have h1 : boltz β N g σ ≤ ∑ σ ∈ A, boltz β N g σ :=
      Finset.single_le_sum (f := fun σ => boltz β N g σ) (fun _ _ => (Real.exp_pos _).le) hσ
    have h2 : boltz β N g τ ≤ ∑ σ ∈ A, boltz β N g σ :=
      Finset.single_le_sum (f := fun σ => boltz β N g σ) (fun _ _ => (Real.exp_pos _).le) hτ
    have h3 : 0 < boltz β N g σ := Real.exp_pos _
    have h4 : 0 < boltz β N g τ := Real.exp_pos _
    rw [abs_mul, abs_of_pos (mul_pos h3 h4), mul_comm, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h4.le (hpos g).le) (abs_nonneg _)

theorem resMean_mono (β : ℝ) (hA : A.Nonempty) {f f' : (I → Spin N) → (I → Spin N) → ℝ}
    (h : ∀ σ ∈ A, ∀ τ ∈ A, f σ τ ≤ f' σ τ) : resMean β N A f ≤ resMean β N A f' := by
  refine integral_mono (res_integrable β hA f) (res_integrable β hA f') fun g => ?_
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ hσ => Finset.sum_le_sum fun τ hτ => ?_)
    (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (h σ hσ τ hτ) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le

theorem resMean_sum (β : ℝ) (hA : A.Nonempty) {J : Type*} (s : Finset J)
    (f : J → (I → Spin N) → (I → Spin N) → ℝ) :
    resMean β N A (fun σ τ => ∑ i ∈ s, f i σ τ) = ∑ i ∈ s, resMean β N A (f i) := by
  unfold resMean
  rw [← integral_finsetSum _ fun i _ => res_integrable β hA (f i)]
  congr 1; funext g
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum]
  exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun σ _ => Finset.sum_comm)).symm

theorem resMean_add_const (β : ℝ) (hA : A.Nonempty) (f : (I → Spin N) → (I → Spin N) → ℝ) (c : ℝ) :
    resMean β N A (fun σ τ => f σ τ + c) = resMean β N A f + c := by
  have h : ∀ g : Noise N, (∑ σ ∈ A, ∑ τ ∈ A, boltz β N g σ * boltz β N g τ * (f σ τ + c)) /
      (∑ σ ∈ A, boltz β N g σ) ^ 2 = (∑ σ ∈ A, ∑ τ ∈ A, boltz β N g σ * boltz β N g τ * f σ τ) /
      (∑ σ ∈ A, boltz β N g σ) ^ 2 + c := by
    intro g
    have hpos : 0 < ∑ σ ∈ A, boltz β N g σ := Finset.sum_pos (fun _ _ => Real.exp_pos _) hA
    have h1 : ∑ σ ∈ A, ∑ τ ∈ A, boltz β N g σ * boltz β N g τ * (f σ τ + c) =
        ∑ σ ∈ A, ∑ τ ∈ A, boltz β N g σ * boltz β N g τ * f σ τ +
          (∑ σ ∈ A, boltz β N g σ) ^ 2 * c := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_mul]
    rw [h1, add_div, mul_div_cancel_left₀ _ (pow_pos hpos 2).ne']
  unfold resMean
  simp only [h]
  rw [integral_add (res_integrable β hA f) (integrable_const c)]
  simp

theorem resMean_neg (β : ℝ) (f : (I → Spin N) → (I → Spin N) → ℝ) :
    resMean β N A (fun σ τ => -f σ τ) = -resMean β N A f := by
  unfold resMean
  rw [← integral_neg]
  congr 1; funext g
  simp only [mul_neg, Finset.sum_neg_distrib, neg_div]

end res

/-- The mean over all pairs of labels, from the means over pairs from different tuples. -/
theorem res_pairs {I : Type} [Fintype I] [DecidableEq I] {N : Network} {A : Finset (I → Spin N)}
    (hA : A.Nonempty) (h : Spin N → Spin N → ℝ) {X δ : ℝ}
    (hX : ∀ i j, resMean β N A (fun σ τ => h (σ i) (τ j)) ≤ X)
    (hδ : ∀ σ ∈ A, ∀ i j, -h (σ i) (σ j) ≤ δ) :
    -(resMean β N A fun σ τ => ∑ i, ∑ j, (h (σ i) (σ j) - h (σ i) (τ j))) ≤
      (Fintype.card I : ℝ) ^ 2 * (X + δ) := by
  rw [← resMean_neg]
  calc resMean β N A (fun σ τ => -∑ i, ∑ j, (h (σ i) (σ j) - h (σ i) (τ j)))
      ≤ resMean β N A (fun σ τ => ∑ i, ∑ j, (h (σ i) (τ j) + δ)) := by
        refine resMean_mono β hA fun σ hσ τ _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun j _ => by linarith [hδ σ hσ i j]
    _ = ∑ i, ∑ j, (resMean β N A (fun σ τ => h (σ i) (τ j)) + δ) := by
        rw [resMean_sum β hA]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [resMean_sum β hA]
        exact Finset.sum_congr rfl fun j _ => resMean_add_const β hA _ δ
    _ ≤ ∑ _i : I, ∑ _j : I, (X + δ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by linarith [hX i j]
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- One pair of replicas from different tuples. -/
theorem res_cross {I : Type} [Fintype I] [DecidableEq I] {N : Network} {A : Finset (I → Spin N)}
    (hA : A.Nonempty) (h : Spin N → Spin N → ℝ) {a P η : ℝ} (ha : 0 < a) (hη : 0 ≤ η)
    (hk1 : (1 : ℝ) ≤ Fintype.card I) (hp : pressure β 0 N ≤ P + η)
    (htl : press β N Finset.univ (fun ρ : Fin 2 → Spin N => N.n * (a * h (ρ 0) (ρ 1))) ≤ 2 * P + η)
    (i j : I) : resMean β N A (fun σ τ => h (σ i) (τ j)) ≤
      (2 * (Fintype.card I * P - press β N A 0) + 2 * Fintype.card I * η) / a := by
  have h1 := (tilt_compare β N hA i j h a).trans (sub_le_sub_right (add_le_add_left htl _) _)
  have h2 : (2 * (Fintype.card I : ℝ) - 2) * pressure β 0 N ≤
      (2 * Fintype.card I - 2) * (P + η) := mul_le_mul_of_nonneg_left hp (by linarith)
  rw [le_div_iff₀ ha, mul_comm]
  linarith

/-- The derivative of the gap along the interpolation is bounded by the gap itself. -/
theorem flow_step {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {N : Network}
    {T : Site N → Site N → ℝ} (hT : IsKernel T) (t : ℝ) {A : Finset (I → Spin N)} (hA : A.Nonempty)
    {a P η δ : ℝ} (ha : 0 < a) (hη : 0 ≤ η) (hp : pressure β 0 (mixNet N hT t) ≤ P + η)
    (htl : press β (mixNet N hT t) Finset.univ (fun ρ : Fin 2 → Spin N =>
      N.n * (a * gapForm N T (spinProd N (ρ 0) (ρ 1)))) ≤ 2 * P + η)
    (hδ : ∀ σ ∈ A, ∀ i j, avg N (fun x => |act T (spinProd N (σ i) (σ j)) x -
      act N.S (spinProd N (σ i) (σ j)) x|) ≤ δ) :
    -(resMean β (mixNet N hT t) A fun σ τ => ∑ i, ∑ j,
        (gapForm N T (spinProd N (σ i) (σ j)) - gapForm N T (spinProd N (σ i) (τ j)))) ≤
      (Fintype.card I : ℝ) ^ 2 * ((2 * (Fintype.card I * P - press β (mixNet N hT t) A 0) +
        2 * Fintype.card I * η) / a + δ) := by
  have hk1 : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have h1 := res_cross (β := β) (N := mixNet N hT t) hA
    (fun ρ ρ' => gapForm N T (spinProd N ρ ρ')) ha hη hk1 hp htl
  refine res_pairs (β := β) (N := mixNet N hT t) hA (fun ρ ρ' => gapForm N T (spinProd N ρ ρ')) h1
    fun σ hσ i j => ?_
  have h2 := (abs_le.mp ((gap_abs N T (z := spinProd N (σ i) (σ j))
    fun x => (abs_spinProd N _ _ x).le).trans (hδ σ hσ i j))).1
  exact neg_le.mp h2

theorem mul_div_eight {x G : ℝ} (hx : x ≠ 0) : x * (G / (8 * x)) = G / 8 := by field_simp

/-- The choice of the constants in the integrated inequality. -/
theorem flow_constants {k c a G E γ δ η g₀ g₁ pA pS P K : ℝ} (hk : 1 ≤ k) (hc : 0 < c) (ha : 0 < a)
    (hη0 : 0 ≤ η) (hE : 0 ≤ E) (hE1 : E ≤ 1) (hG : G = E * γ) (_hK : 0 ≤ K)
    (hδ : c * k ^ 2 * δ = G / 8) (hη : (2 * k + 2 * c * k ^ 3 / a) * η = G / 8)
    (hode : E * g₁ - c * k ^ 2 * (2 * k * η / a + δ) ≤ g₀) (h1 : γ - k * η ≤ g₁)
    (h0 : g₀ = k * P - pA) (hS : -η ≤ pS - P) : pA - k * pS ≤ -(G / 2) := by
  have h3 : E * (γ - k * η) ≤ E * g₁ := mul_le_mul_of_nonneg_left h1 hE
  have h7 : c * k ^ 2 * (2 * k * η / a) = 2 * c * k ^ 3 / a * η := by field_simp
  have h8 := mul_le_mul_of_nonneg_left hS (zero_le_one.trans hk)
  have h9 : 0 ≤ k * η := mul_nonneg (zero_le_one.trans hk) hη0
  have h10 : E * (k * η) ≤ k * η := mul_le_of_le_one_left h9 hE1
  have h11 : 0 ≤ 2 * c * k ^ 3 / a * η := by positivity
  have h12 : 0 ≤ G := by nlinarith
  rw [mul_add, h7, hδ] at hode
  nlinarith

/-- (6.3). The constants `δ` and `γ'` depend on `β`, the number of replicas and `γ` alone. -/
theorem transfer (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) (I : Type) [Fintype I]
    [DecidableEq I] [Nonempty I] {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ γ' : ℝ, 0 < δ ∧ 0 < γ' ∧ ∀ M : ℕ, ∃ (L : ℕ) (b e : ℝ), 0 < b ∧ 0 < e ∧
      ∀ N : Network, (∀ x y, N.S x y ≤ b) → ∀ part : Site N → Fin M,
        (∀ x, L ≤ binCard part x) → cut N part ≤ e → ∀ A : Set (I → Spin N),
          (∀ σ ∈ A, ∀ i j, avg N (fun x => |act (binKernel part) (spinProd N (σ i) (σ j)) x -
            act N.S (spinProd N (σ i) (σ j)) x|) ≤ δ) →
          annProb β (binNet N part) A ≤ Real.exp (-γ * N.n) →
            annProb β N A ≤ Real.exp (-γ' * N.n) := by
  obtain ⟨a, ha, htilt⟩ := tilt_pressure C hβ hμ
  have hβ0 : 0 < β := by linarith
  set P := parisi β μ
  set k : ℝ := (Fintype.card I : ℝ) with hk
  have hk1 : 1 ≤ k := by rw [hk]; exact_mod_cast Fintype.card_pos (α := I)
  set c : ℝ := β ^ 2 / 4 with hc
  have hc0 : 0 < c := by positivity
  set K : ℝ := 2 * c * k ^ 2 / a with hK
  have hK0 : 0 ≤ K := by positivity
  set G : ℝ := Real.exp (-K) * γ with hG
  have hG0 : 0 < G := by positivity
  obtain ⟨γ', hγ', hsmall⟩ := annealed_small β I (θ := G / 2) (by positivity)
  set δ : ℝ := G / (8 * (c * k ^ 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  set η : ℝ := G / (8 * (2 * k + 2 * c * k ^ 3 / a)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨b₁, hb₁, hP⟩ := pressure_near C hβ0 hμ hη0
  refine ⟨δ, γ', hδ0, hγ', fun M => ?_⟩
  obtain ⟨L, b₂, e, hb₂, he, ht⟩ := htilt M η hη0
  set L' : ℕ := max L (⌈1 / b₁⌉₊ + 1)
  have hL' : 0 < L' := lt_max_of_lt_right (Nat.succ_pos _)
  have hL : 1 / (L' : ℝ) ≤ b₁ := by
    have hpos : (0 : ℝ) < L' := by exact_mod_cast hL'
    rw [div_le_iff₀ hpos]
    have h1 : 1 / b₁ ≤ (L' : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (Nat.le_succ _).trans (le_max_right L _))
    rw [div_le_iff₀ hb₁] at h1
    linarith
  refine ⟨L', min b₁ b₂, e, lt_min hb₁ hb₂, he, fun N hN part hpart hcut A₀ hA₀ hprob => ?_⟩
  -- the event as a finite set
  set A : Finset (I → Spin N) := (Set.toFinite A₀).toFinset with hAdef
  have hAcoe : (A : Set (I → Spin N)) = A₀ := (Set.toFinite A₀).coe_toFinset
  rcases A.eq_empty_or_nonempty with hAe | hA
  · have h0 : A₀ = ∅ := by rw [← hAcoe, hAe]; simp
    rw [h0]
    unfold annProb
    simp only [Set.indicator_empty]
    rw [annMean_const]
    exact (Real.exp_pos _).le
  have hAmem : ∀ σ ∈ A, σ ∈ A₀ := fun σ hσ => (Set.toFinite A₀).mem_toFinset.mp hσ
  have hb1 : ∀ x y, N.S x y ≤ b₁ := fun x y => (hN x y).trans (min_le_left _ _)
  have hb2 : ∀ x y, N.S x y ≤ b₂ := fun x y => (hN x y).trans (min_le_right _ _)
  have hB := binKernel_isKernel part
  have hBb : ∀ x y, binKernel part x y ≤ b₁ :=
    fun x y => (binKernel_le part hL' hpart x y).trans hL
  -- the function of the interpolation
  set g : ℝ → ℝ := fun t => k * P - press β (mixNet N hB t) A 0 with hg
  obtain ⟨hcont, hder⟩ := press_interp β N hB hA
  have hD0 : 0 ≤ c * k ^ 2 * (2 * k * η / a + δ) := by positivity
  have hode : Real.exp (-K) * g 1 - c * k ^ 2 * (2 * k * η / a + δ) ≤ g 0 := by
    refine linear_ode_bound hK0 hD0 (continuousOn_const.sub hcont) (fun t ht => (hder t ht).const_sub _) ?_
    intro t htt
    have h := flow_step hB t hA ha hη0.le (sub_le_iff_le_add'.mp (abs_le.mp (hP (mixNet N hB t)
      fun x y => mixKernel_le hb1 hBb t x y)).2)
      (ht N hb2 part (fun x => (le_max_left _ _).trans (hpart x)) hcut t)
      (fun σ hσ => hA₀ σ (hAmem σ hσ))
    have h5 := mul_le_mul_of_nonneg_left h hc0.le
    have h6 : c * (k ^ 2 * ((2 * g t + 2 * k * η) / a + δ)) =
        K * g t + c * k ^ 2 * (2 * k * η / a + δ) := by rw [hK]; field_simp; ring
    rw [← h6, neg_mul_eq_mul_neg]
    exact h5
  -- the endpoints
  have h1 : press β (mixNet N hB 1) A 0 = press β (binNet N part) A 0 := by
    refine press_congr β N _ _ (funext fun x => funext fun y => ?_) A 0
    simp [mixKernel, unitClamp]
  have h0 : press β (mixNet N hB 0) A 0 = press β N A 0 := by
    refine (press_congr β N _ N.isKernel (funext fun x => funext fun y => ?_) A 0).trans rfl
    simp [mixKernel, unitClamp]
  have hg1 : γ - k * η ≤ g 1 := by
    have h2 := press_le_of_annProb hA (β := β) (N := binNet N part) (θ := γ)
      (by rw [hAcoe]; exact hprob)
    have h3 := (abs_le.mp (hP (binNet N part) hBb)).2
    have h4 : g 1 = k * P - press β (binNet N part) A 0 := by rw [hg]; simp only [h1]
    have h5 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hk1)
    rw [h4]
    linarith
  have hpS := (abs_le.mp (hP N hb1)).1
  rw [← hAcoe]
  refine hsmall N A hA ?_
  have h2 : g 0 = k * P - press β N A 0 := by rw [hg]; simp only [h0]
  refine flow_constants hk1 hc0 ha hη0.le (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith)) hG hK0 ?_ ?_ hode hg1 h2 hpS
  · exact mul_div_eight (by positivity)
  · exact mul_div_eight (by positivity)

end SpinGlass
