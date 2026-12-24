-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomEnergy
public import SpinGlass.Proofs.MomCover
public import SpinGlass.Proofs.MomIbp

/-! Restricted pressures and annealed probabilities, the pressure of a union of classes, and
the derivatives of the pressure in the kernel and in the temperature. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The coefficients of a single system, as a function on the one-point index set. -/
theorem pressure_eq (β : ℝ) (N : Network) :
    pressure β 0 N = (∫ g, logSum Finset.univ (coef (I := Unit) β N) 0 g
      ∂stdG (Site N × Site N)) / N.n := by
  unfold pressure
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  unfold logSum
  simp only [← boltz_eq]
  rw [sum_boltz]
  simp

/-- `G^{⊗I}(A)` as the exponential of a difference of log-sums. -/
theorem gibbsN_sum_eq (β : ℝ) (N : Network) {A : Finset (I → Spin N)} (hA : A.Nonempty)
    (g : Noise N) : ∑ σ ∈ A, gibbsN β N g σ = Real.exp (logSum A (coef β N) 0 g -
      Fintype.card I * logSum Finset.univ (coef (I := Unit) β N) 0 g) := by
  have hZ : 0 < ∑ τ, Real.exp (energy β N g τ) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hA' : 0 < ∑ σ ∈ A, boltz β N g σ := Finset.sum_pos (fun _ _ => Real.exp_pos _) hA
  have h1 : logSum Finset.univ (coef (I := Unit) β N) 0 g =
      Real.log (∑ τ, Real.exp (energy β N g τ)) := by
    unfold logSum
    simp only [← boltz_eq]
    rw [sum_boltz]; simp
  have h2 : logSum A (coef β N) 0 g = Real.log (∑ σ ∈ A, boltz β N g σ) := by
    unfold logSum; simp only [← boltz_eq]
  rw [h1, h2, Real.exp_sub, Real.exp_log hA', Real.exp_nat_mul, Real.exp_log hZ, Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => gibbsN_eq β N g σ

theorem annProb_coe (β : ℝ) (N : Network) (A : Finset (I → Spin N)) :
    annProb β N (A : Set (I → Spin N)) = ∫ g, ∑ σ ∈ A, gibbsN β N g σ ∂noiseLaw N := by
  classical
  unfold annProb annMean
  congr 1; funext g
  simp only [Set.indicator_apply, Finset.mem_coe, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- An annealed probability is exponentially small when the restricted pressure is smaller
than `k` times the pressure. -/
theorem annealed_small (β : ℝ) (I : Type) [Fintype I] [DecidableEq I] {θ : ℝ} (hθ : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : Network) (A : Finset (I → Spin N)), A.Nonempty →
      press β N A 0 - Fintype.card I * pressure β 0 N ≤ -θ →
        annProb β N (A : Set (I → Spin N)) ≤ Real.exp (-c * N.n) := by
  set k : ℝ := (Fintype.card I : ℝ)
  -- the variance bound is `K n`
  set K : ℝ := 4 * β ^ 2 * k ^ 2 + 1 with hK
  have hKpos : 0 < K := by positivity
  set t : ℝ := min 1 (θ / (2 * K)) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htK : t * K ≤ θ / 2 := by
    have : t ≤ θ / (2 * K) := min_le_right _ _
    calc t * K ≤ θ / (2 * K) * K := by gcongr
      _ = θ / 2 := by field_simp
  refine ⟨t * θ / 2, by positivity, fun N A hA h => ?_⟩
  have hn := N_pos N
  obtain ⟨hint, hexp⟩ := logSum_diff_conc hA (Finset.univ_nonempty (α := Unit → Spin N))
    (coef β N) 0 (coef β N) 0 (V := β ^ 2 * k ^ 2 * N.n / 2) (V' := β ^ 2 * N.n / 2) k
    (fun σ _ => coef_sq_le β N σ)
    (fun σ _ => by simpa using coef_sq_le (I := Unit) β N σ)
  obtain ⟨hexpi, hexp⟩ := hexp t
  set X : Noise N → ℝ := fun g => logSum A (coef β N) 0 g -
    k * logSum Finset.univ (coef (I := Unit) β N) 0 g with hX
  set m : ℝ := ∫ g, X g ∂stdG (Site N × Site N) with hm
  have hmean : m ≤ -θ * N.n := by
    have h1 : m = (press β N A 0 - k * pressure β 0 N) * N.n := by
      rw [hm, press_eq, pressure_eq, hX, integral_sub (logSum_integrable hA _ _)
        ((logSum_integrable Finset.univ_nonempty _ _).const_mul k), integral_const_mul]
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_right h hn.le
  have hneg : ∀ g, X g ≤ 0 := by
    intro g
    have h1 : Real.exp (X g) ≤ 1 := by
      rw [hX, ← gibbsN_sum_eq β N hA g, ← gibbsN_sum β N g (I := I)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun σ _ _ => gibbsN_nonneg β N g σ
    exact Real.exp_le_one_iff.mp h1
  have h0 : annProb β N (A : Set (I → Spin N)) = ∫ g, Real.exp (X g) ∂stdG (Site N × Site N) := by
    rw [annProb_coe]
    exact integral_congr_ae (Eventually.of_forall fun g => gibbsN_sum_eq β N hA g)
  have hint1 : Integrable (fun g => Real.exp (X g)) (stdG (Site N × Site N)) := by
    have := (logSum_diff_conc hA (Finset.univ_nonempty (α := Unit → Spin N))
      (coef β N) 0 (coef β N) 0 (V := β ^ 2 * k ^ 2 * N.n / 2) (V' := β ^ 2 * N.n / 2) k
      (fun σ _ => coef_sq_le β N σ)
      (fun σ _ => by simpa using coef_sq_le (I := Unit) β N σ)).2 1
    simpa using this.1
  rw [h0]
  calc ∫ g, Real.exp (X g) ∂stdG (Site N × Site N)
      ≤ ∫ g, Real.exp (t * X g) ∂stdG (Site N × Site N) := by
        refine integral_mono hint1 hexpi fun g => Real.exp_le_exp.mpr ?_
        nlinarith [hneg g]
    _ = Real.exp (t * m) * ∫ g, Real.exp (t * (X g - m)) ∂stdG (Site N × Site N) := by
        rw [← integral_const_mul]
        congr 1; funext g
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (t * m) * Real.exp (4 * t ^ 2 *
          (β ^ 2 * k ^ 2 * N.n / 2 + k ^ 2 * (β ^ 2 * N.n / 2))) := by
        gcongr
    _ ≤ Real.exp (-(t * θ / 2) * N.n) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h2 : t * m ≤ t * (-θ * N.n) := by gcongr
        have h3 : 4 * t ^ 2 * (β ^ 2 * k ^ 2 * N.n / 2 + k ^ 2 * (β ^ 2 * N.n / 2)) ≤
            t * (t * K) * N.n := by
          rw [hK]
          have : 0 ≤ t * t * N.n := by positivity
          nlinarith
        have h4 : t * (t * K) * N.n ≤ t * (θ / 2) * N.n := by gcongr
        nlinarith

/-- The converse by Jensen's inequality. -/
theorem press_le_of_annProb {β : ℝ} {N : Network} {A : Finset (I → Spin N)} (hA : A.Nonempty)
    {θ : ℝ} (h : annProb β N (A : Set (I → Spin N)) ≤ Real.exp (-θ * N.n)) :
    press β N A 0 - Fintype.card I * pressure β 0 N ≤ -θ := by
  have hn := N_pos N
  set k : ℝ := (Fintype.card I : ℝ)
  obtain ⟨hint, hexp⟩ := logSum_diff_conc hA (Finset.univ_nonempty (α := Unit → Spin N))
    (coef β N) 0 (coef β N) 0 (V := β ^ 2 * k ^ 2 * N.n / 2) (V' := β ^ 2 * N.n / 2) k
    (fun σ _ => coef_sq_le β N σ)
    (fun σ _ => by simpa using coef_sq_le (I := Unit) β N σ)
  have hexp1 := (hexp 1).1
  simp only [one_mul] at hexp1
  have h0 : annProb β N (A : Set (I → Spin N)) = ∫ g, Real.exp (logSum A (coef β N) 0 g -
      k * logSum Finset.univ (coef (I := Unit) β N) 0 g) ∂stdG (Site N × Site N) := by
    rw [annProb_coe]
    exact integral_congr_ae (Eventually.of_forall fun g => gibbsN_sum_eq β N hA g)
  have hJ := convexOn_exp.map_integral_le (μ := stdG (Site N × Site N))
    Real.continuous_exp.continuousOn isClosed_univ (Eventually.of_forall fun g => Set.mem_univ _)
    hint hexp1
  rw [← h0] at hJ
  have h1 := Real.exp_le_exp.mp (hJ.trans h)
  rw [integral_sub (logSum_integrable hA _ _)
    ((logSum_integrable Finset.univ_nonempty _ _).const_mul k), integral_const_mul] at h1
  rw [press_eq, pressure_eq, ← mul_div_assoc, ← sub_div, div_le_iff₀ hn]
  exact h1

/-- The pressure of all configurations from the pressures of the classes of a cover. -/
theorem press_cover (β : ℝ) (N : Network) (V : (I → Spin N) → ℝ) {ι : Type} [Fintype ι]
    (cls : ι → Finset (I → Spin N)) (hcov : ∀ σ, ∃ i, σ ∈ cls i) {Q t ε : ℝ} (ht : 0 < t)
    (ht' : t ≤ 1) (hcard : (Fintype.card ι : ℝ) ≤ Real.exp (ε * N.n))
    (hQ : ∀ i, (cls i).Nonempty → press β N (cls i) V ≤ Q) :
    press β N Finset.univ V ≤ Q + ε / t + 2 * t * (β ^ 2 * (Fintype.card I : ℝ) ^ 2) := by
  have hn := N_pos N
  have hι : 0 < (Fintype.card ι : ℝ) := by
    obtain ⟨i, _⟩ := hcov fun _ _ => true
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have h := logSum_cover (A := Finset.univ) (Finset.univ_nonempty (α := I → Spin N)) cls
    (fun σ _ => hcov σ) (coef β N) V (V := β ^ 2 * (Fintype.card I : ℝ) ^ 2 * N.n / 2)
    (Q := Q * N.n) (fun σ => coef_sq_le β N σ) ht ht' (fun i hi => by
      have := hQ i hi
      rwa [press_eq, div_le_iff₀ hn] at this)
  have hlog : Real.log (Fintype.card ι) ≤ ε * N.n := by
    rw [← Real.log_exp (ε * N.n)]
    exact Real.log_le_log hι hcard
  rw [press_eq, div_le_iff₀ hn]
  refine h.trans ?_
  have : Real.log (Fintype.card ι) / t ≤ ε * N.n / t := by gcongr
  calc _ ≤ Q * N.n + ε * N.n / t + 4 * t * (β ^ 2 * (Fintype.card I : ℝ) ^ 2 * N.n / 2) := by
        linarith
    _ = _ := by ring

/-- A pressure is monotone in the tilt and in the set. -/
theorem press_mono_tilt (β : ℝ) (N : Network) {A : Finset (I → Spin N)} (hA : A.Nonempty)
    {V : (I → Spin N) → ℝ} {c : ℝ} (hV : ∀ σ ∈ A, V σ ≤ N.n * c) :
    press β N A V ≤ press β N A 0 + c := by
  have hn := N_pos N
  rw [press_eq, press_eq, div_add' _ _ _ hn.ne', div_le_div_iff_of_pos_right hn]
  have h1 : ∫ g, (logSum A (coef β N) 0 g + c * N.n) ∂stdG (Site N × Site N) =
      ∫ g, logSum A (coef β N) 0 g ∂stdG (Site N × Site N) + c * N.n := by
    rw [integral_add (logSum_integrable hA _ _) (integrable_const _)]; simp
  rw [← h1]
  refine integral_mono (logSum_integrable hA _ _)
    ((logSum_integrable hA _ _).add (integrable_const _)) fun g => ?_
  have hpos : ∀ b : (I → Spin N) → ℝ, 0 < ∑ σ ∈ A, wt (coef β N) b g σ :=
    fun b => Finset.sum_pos (fun _ _ => Real.exp_pos _) hA
  unfold logSum
  rw [← Real.log_exp (c * N.n), ← Real.log_mul (hpos 0).ne' (Real.exp_pos _).ne', Finset.sum_mul]
  refine Real.log_le_log (hpos V) (Finset.sum_le_sum fun σ hσ => ?_)
  unfold wt
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have := hV σ hσ
  simp only [Pi.zero_apply, zero_add]
  linarith

/-- The derivative of the restricted pressure along `(1 - t) S + t T`. -/
theorem press_interp (β : ℝ) (N : Network) {T : Site N → Site N → ℝ} (hT : IsKernel T)
    {A : Finset (I → Spin N)} (hA : A.Nonempty) :
    ContinuousOn (fun t => press β (mixNet N hT t) A 0) (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t => press β (mixNet N hT t) A 0)
      (β ^ 2 / 4 * resMean β (mixNet N hT t) A fun σ τ => ∑ a, ∑ b,
        (gapForm N T (spinProd N (σ a) (σ b)) - gapForm N T (spinProd N (σ a) (τ b)))) t := by
  have hn := N_pos N
  obtain ⟨hc, hd⟩ := logSum_weight_deriv hA (pairSum β N) 0 (fun e => N.S e.1 e.2)
    (fun e => T e.1 e.2) (fun e => N.nonneg _ _) (fun e => hT.nonneg _ _)
  -- the coefficients agree on the unit interval
  have hco : ∀ t ∈ Set.Icc (0 : ℝ) 1, coef (I := I) β (mixNet N hT t) =
      fun σ e => Real.sqrt ((1 - t) * N.S e.1 e.2 + t * T e.1 e.2) * pairSum β N σ e := by
    intro t ht
    funext σ e
    unfold coef
    simp only [mixKernel, clamp_of_mem ht]
    rfl
  have hpr : ∀ t ∈ Set.Icc (0 : ℝ) 1, press β (mixNet N hT t) A 0 = (∫ g, logSum A
      (fun c e => Real.sqrt ((1 - t) * N.S e.1 e.2 + t * T e.1 e.2) * pairSum β N c e) 0 g
        ∂stdG (Site N × Site N)) / N.n := by
    intro t ht
    rw [press_eq, hco t ht]
  refine ⟨(hc.div_const _).congr fun t ht => hpr t ht, fun t ht => ?_⟩
  have hev : (fun t => press β (mixNet N hT t) A 0) =ᶠ[𝓝 t] fun t => (∫ g, logSum A
      (fun c e => Real.sqrt ((1 - t) * N.S e.1 e.2 + t * T e.1 e.2) * pairSum β N c e) 0 g
        ∂stdG (Site N × Site N)) / N.n := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact hpr u ⟨hu.1.le, hu.2.le⟩
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  convert (hd t ht).div_const (N.n : ℝ) using 1
  rw [resMean_eq, hco t ⟨ht.1.le, ht.2.le⟩]
  have hform : ∀ σ τ : I → Spin N, ∑ e : Site N × Site N, (T e.1 e.2 - N.S e.1 e.2) *
      (pairSum β N σ e * (pairSum β N σ e - pairSum β N τ e)) =
      β ^ 2 / 2 * N.n * ∑ a, ∑ b,
        (gapForm N T (spinProd N (σ a) (σ b)) - gapForm N T (spinProd N (σ a) (τ b))) := by
    intro σ τ
    have hsy : ∀ x y, (fun x y => T x y - N.S x y) x y = (fun x y => T x y - N.S x y) y x :=
      fun x y => by simp only [hT.symm x y, N.symm x y]
    have h1 := pairSum_form β N hsy σ σ
    have h2 := pairSum_form β N hsy σ τ
    have hq : ∀ v, quad N (fun x y => T x y - N.S x y) v = gapForm N T v := by
      intro v
      unfold gapForm quad avg act
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp only [sub_mul]
    simp only [hq] at h1 h2
    calc _ = ∑ e : Site N × Site N, (T e.1 e.2 - N.S e.1 e.2) * (pairSum β N σ e * pairSum β N σ e) -
        ∑ e : Site N × Site N, (T e.1 e.2 - N.S e.1 e.2) * (pairSum β N σ e * pairSum β N τ e) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ = _ := by
          rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib, mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
  simp only [hform]
  have htilt : ∀ (s : (I → Spin N) → Site N × Site N → ℝ) (c : ℝ)
      (f : (I → Spin N) → (I → Spin N) → ℝ) (g : Noise N),
      tilt2 A s 0 (fun σ τ => c * f σ τ) g = c * tilt2 A s 0 f g := by
    intro s c f g
    unfold tilt2
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  simp only [htilt]
  rw [integral_const_mul]
  field_simp
  ring

end SpinGlass
