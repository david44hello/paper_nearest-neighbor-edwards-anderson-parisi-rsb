-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomPress

/-! The tilt by a function of two replicas from different tuples, and the derivative of the
pressure in the temperature. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

/-- Convexity in the coefficient of the tilt and removal of the restriction. On the right the
first pressure is that of two single replicas. -/
theorem tilt_compare {I : Type} [Fintype I] [DecidableEq I] (β : ℝ) (N : Network)
    {A : Finset (I → Spin N)} (hA : A.Nonempty) (i j : I) (H : Spin N → Spin N → ℝ) (a : ℝ) :
    a * resMean β N A (fun σ τ => H (σ i) (τ j)) ≤
      press β N Finset.univ (fun ρ : Fin 2 → Spin N => N.n * (a * H (ρ 0) (ρ 1))) +
        (2 * Fintype.card I - 2) * pressure β 0 N - 2 * press β N A 0 := by
  classical
  have hn := N_pos N
  set V : (Fin 2 → Spin N) → ℝ := fun ρ => N.n * (a * H (ρ 0) (ρ 1)) with hV
  set n : ℝ := (N.n : ℝ)
  set k : ℝ := (Fintype.card I : ℝ)
  set f : (I → Spin N) → (I → Spin N) → ℝ := fun σ τ => H (σ i) (τ j) with hf
  -- the inequality for one disorder
  have hpt : ∀ g : Noise N, n * a * tilt2 A (coef β N) 0 f g ≤
      logSum Finset.univ (coef β N) V g + (2 * k - 2) * logSum Finset.univ (coef (I := Unit) β N) 0 g -
        2 * logSum A (coef β N) 0 g := by
    intro g
    set W : Spin N → ℝ := fun τ => Real.exp (energy β N g τ)
    set Z : ℝ := ∑ τ, W τ
    have hW : ∀ τ, 0 < W τ := fun τ => Real.exp_pos _
    have hZ : 0 < Z := Finset.sum_pos (fun τ _ => hW τ) Finset.univ_nonempty
    set w : (I → Spin N) → ℝ := fun σ => boltz β N g σ
    have hw : ∀ σ, 0 < w σ := fun σ => Real.exp_pos _
    set ZA : ℝ := ∑ σ ∈ A, w σ with hZA
    have hZA0 : 0 < ZA := Finset.sum_pos (fun σ _ => hw σ) hA
    have hwt : ∀ σ : I → Spin N, wt (coef β N) 0 g σ = w σ := fun σ => (boltz_eq β N g σ).symm
    set m : ℝ := tilt2 A (coef β N) 0 f g with hm
    -- Jensen for the product of the normalized weights
    set p : (I → Spin N) × (I → Spin N) → ℝ := fun z => w z.1 * w z.2 / ZA ^ 2
    have hp0 : ∀ z ∈ A ×ˢ A, 0 ≤ p z := fun z _ =>
      div_nonneg (mul_pos (hw _) (hw _)).le (sq_nonneg _)
    have hp1 : ∑ z ∈ A ×ˢ A, p z = 1 := by
      simp only [p]
      rw [← Finset.sum_div, Finset.sum_product, ← Finset.sum_mul_sum, ← sq]
      exact div_self (pow_pos hZA0 2).ne'
    have hJ := convexOn_exp.map_sum_le (t := A ×ˢ A) (w := p) (p := fun z => n * a * f z.1 z.2)
      hp0 hp1 fun _ _ => Set.mem_univ _
    simp only [smul_eq_mul] at hJ
    have hmean : ∑ z ∈ A ×ˢ A, p z * (n * a * f z.1 z.2) = n * a * m := by
      rw [hm]; unfold tilt2
      simp only [hwt, p]
      rw [Finset.sum_product, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => by ring
    rw [hmean] at hJ
    -- removal of the restriction, and the sums over the other replicas
    have hfac : ∀ (i : I) (G : Spin N → ℝ),
        Z * ∑ σ : I → Spin N, w σ * G (σ i) = Z ^ Fintype.card I * ∑ ρ, W ρ * G ρ := by
      intro i G
      have h1 : ∀ σ : I → Spin N, w σ * G (σ i) =
          ∏ b, W (σ b) * (if b = i then G (σ b) else 1) := by
        intro σ
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun b => G (σ b)]
        simp only [Finset.mem_univ, ite_true, w, boltz, W]
        rw [Real.exp_sum]
      simp only [h1]
      have h2 := (Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset (Spin N)))
        fun b τ => W τ * (if b = i then G τ else 1)).symm
      rw [Fintype.piFinset_univ] at h2
      rw [h2, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have h3 : ∏ b ∈ Finset.univ.erase i, ∑ τ, W τ * (if b = i then G τ else 1) =
          Z ^ (Fintype.card I - 1) := by
        rw [Finset.prod_congr rfl fun b hb => ?_, Finset.prod_const, Finset.card_erase_of_mem
          (Finset.mem_univ i), Finset.card_univ]
        simp [Finset.ne_of_mem_erase hb, Z]
      rw [h3]
      simp only [ite_true]
      have h4 : Z ^ Fintype.card I = Z * Z ^ (Fintype.card I - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)]
      rw [h4]; ring
    set K : Spin N → Spin N → ℝ := fun ρ ρ' => Real.exp (n * a * H ρ ρ')
    set B : ℝ := ∑ ρ, ∑ ρ', W ρ * W ρ' * K ρ ρ' with hB
    have hall : Z ^ 2 * ∑ σ : I → Spin N, ∑ τ : I → Spin N, w σ * w τ * K (σ i) (τ j) =
        (Z ^ Fintype.card I) ^ 2 * B := by
      have h1 : ∀ σ : I → Spin N, Z * ∑ τ : I → Spin N, w σ * w τ * K (σ i) (τ j) =
          Z ^ Fintype.card I * (w σ * ∑ ρ', W ρ' * K (σ i) ρ') := by
        intro σ
        have h2 := hfac j fun ρ' => K (σ i) ρ'
        calc _ = w σ * (Z * ∑ τ : I → Spin N, w τ * K (σ i) (τ j)) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun τ _ => by ring
          _ = _ := by rw [h2]; ring
      have h3 := hfac i fun ρ => ∑ ρ', W ρ' * K ρ ρ'
      calc _ = Z * ∑ σ : I → Spin N, Z * ∑ τ : I → Spin N, w σ * w τ * K (σ i) (τ j) := by
            rw [← Finset.mul_sum]; ring
        _ = Z ^ Fintype.card I * (Z * ∑ σ : I → Spin N, w σ * ∑ ρ', W ρ' * K (σ i) ρ') := by
            simp only [h1]; rw [← Finset.mul_sum]; ring
        _ = _ := by
            rw [h3, hB, sq, mul_assoc]
            congr 2
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ρ' _ => by ring
    have hB0 : 0 < B := Finset.sum_pos (fun ρ _ => Finset.sum_pos (fun ρ' _ =>
      mul_pos (mul_pos (hW ρ) (hW ρ')) (Real.exp_pos _)) Finset.univ_nonempty) Finset.univ_nonempty
    have hres : ∑ z ∈ A ×ˢ A, p z * Real.exp (n * a * f z.1 z.2) ≤
        (Z ^ Fintype.card I) ^ 2 * B / (Z ^ 2 * ZA ^ 2) := by
      rw [le_div_iff₀ (by positivity), ← hall]
      have h1 : ∑ z ∈ A ×ˢ A, p z * Real.exp (n * a * f z.1 z.2) * ZA ^ 2 =
          ∑ σ ∈ A, ∑ τ ∈ A, w σ * w τ * K (σ i) (τ j) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
        simp only [p, K, hf]
        have := hZA0.ne'
        field_simp
      have h2 : ∑ σ ∈ A, ∑ τ ∈ A, w σ * w τ * K (σ i) (τ j) ≤
          ∑ σ : I → Spin N, ∑ τ : I → Spin N, w σ * w τ * K (σ i) (τ j) := by
        have h0 : ∀ σ τ : I → Spin N, 0 ≤ w σ * w τ * K (σ i) (τ j) :=
          fun σ τ => (mul_pos (mul_pos (hw σ) (hw τ)) (Real.exp_pos _)).le
        calc _ ≤ ∑ σ ∈ A, ∑ τ : I → Spin N, w σ * w τ * K (σ i) (τ j) :=
              Finset.sum_le_sum fun σ _ => Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ _) fun τ _ _ => h0 σ τ
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun σ _ _ => Finset.sum_nonneg fun τ _ => h0 σ τ
      calc _ = Z ^ 2 * ∑ z ∈ A ×ˢ A, p z * Real.exp (n * a * f z.1 z.2) * ZA ^ 2 := by
            rw [← Finset.sum_mul]; ring
        _ ≤ _ := by rw [h1]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have hlog := Real.log_le_log (Real.exp_pos _) (hJ.trans hres)
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) hB0.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have e1 : logSum Finset.univ (coef β N) V g = Real.log B := by
      unfold logSum
      congr 1
      have h1 : ∀ ρ : Fin 2 → Spin N, wt (coef β N) V g ρ = W (ρ 0) * W (ρ 1) * K (ρ 0) (ρ 1) := by
        intro ρ
        simp only [wt, W, K, hV]
        rw [← energy_sum, Fin.sum_univ_two, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      simp only [h1, hB]
      rw [← Finset.sum_product', Finset.univ_product_univ]
      exact Equiv.sum_comp (finTwoArrowEquiv (Spin N)) fun z => W z.1 * W z.2 * K z.1 z.2
    have e2 : logSum Finset.univ (coef (I := Unit) β N) 0 g = Real.log Z := by
      unfold logSum
      simp only [← boltz_eq]
      rw [sum_boltz]; simp [Z, W]
    have e3 : logSum A (coef β N) 0 g = Real.log ZA := by
      unfold logSum; simp only [hwt]; rfl
    rw [e1, e2, e3]
    push_cast at hlog
    linarith
  -- integration over the disorder
  have hi1 := logSum_integrable (Finset.univ_nonempty (α := Fin 2 → Spin N)) (coef β N) V
  have hi2 := logSum_integrable (Finset.univ_nonempty (α := Unit → Spin N)) (coef β N) 0
  have hi3 := logSum_integrable hA (coef β N) 0
  have hi4 : Integrable (fun g => tilt2 A (coef β N) 0 f g) (stdG (Site N × Site N)) := by
    have hc : ∀ σ : I → Spin N, Continuous fun g => wt (coef β N) 0 g σ := fun σ => by
      unfold wt; fun_prop
    have hpos : ∀ g, 0 < ∑ σ ∈ A, wt (coef β N) 0 g σ := fun g => sum_wt_pos hA _ _ g
    refine (integrable_const (∑ σ ∈ A, ∑ τ ∈ A, |f σ τ|)).mono' ?_ (Eventually.of_forall fun g => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      unfold tilt2
      refine Continuous.div ?_ ?_ fun g => (pow_pos (hpos g) 2).ne'
      · exact continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun τ _ =>
          ((hc σ).mul (hc τ)).mul continuous_const
      · exact (continuous_finsetSum _ fun σ _ => hc σ).pow 2
    · unfold tilt2
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hpos g) 2),
        div_le_iff₀ (pow_pos (hpos g) 2), Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ hσ => ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ hτ => ?_)
      have h1 : wt (coef β N) 0 g σ ≤ ∑ σ ∈ A, wt (coef β N) 0 g σ :=
        Finset.single_le_sum (f := fun σ => wt (coef β N) 0 g σ) (fun σ _ => (wt_pos _ _ g σ).le) hσ
      have h2 : wt (coef β N) 0 g τ ≤ ∑ σ ∈ A, wt (coef β N) 0 g σ :=
        Finset.single_le_sum (f := fun σ => wt (coef β N) 0 g σ) (fun σ _ => (wt_pos _ _ g σ).le) hτ
      rw [abs_mul, abs_of_pos (mul_pos (wt_pos _ _ g σ) (wt_pos _ _ g τ)), mul_comm, sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul h1 h2 (wt_pos _ _ g τ).le (hpos g).le) (abs_nonneg _)
  have hint := integral_mono (hi4.const_mul (n * a))
    ((hi1.add (hi2.const_mul (2 * k - 2))).sub (hi3.const_mul 2)) hpt
  have e4 : ∫ g, (logSum Finset.univ (coef β N) V g + (2 * k - 2) *
      logSum Finset.univ (coef (I := Unit) β N) 0 g - 2 * logSum A (coef β N) 0 g)
        ∂stdG (Site N × Site N) = ∫ g, logSum Finset.univ (coef β N) V g ∂stdG (Site N × Site N) +
      (2 * k - 2) * ∫ g, logSum Finset.univ (coef (I := Unit) β N) 0 g ∂stdG (Site N × Site N) -
        2 * ∫ g, logSum A (coef β N) 0 g ∂stdG (Site N × Site N) := by
    have h1 : Integrable (fun g => logSum Finset.univ (coef β N) V g + (2 * k - 2) *
        logSum Finset.univ (coef (I := Unit) β N) 0 g) (stdG (Site N × Site N)) :=
      hi1.add (hi2.const_mul _)
    rw [integral_sub h1 (hi3.const_mul 2), integral_add hi1 (hi2.const_mul _),
      integral_const_mul, integral_const_mul]
  have hint' := hint.trans_eq e4
  rw [integral_const_mul] at hint'
  rw [press_eq, press_eq, pressure_eq, resMean_eq]
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (hint'.trans (le_of_eq ?_))) hn
  · ring
  · have h1 : ∀ x : ℝ, x = n * (x / n) := fun x => (mul_div_cancel₀ x hn.ne').symm
    change _ = n * (_ / n + _ * (_ / n) - 2 * (_ / n))
    rw [mul_sub, mul_add, ← h1, mul_left_comm n, ← h1, mul_left_comm n, ← h1]

/-- The pressure is convex in the inverse temperature, and its derivative is
`(β/2) (1 - 𝔼 ⟨(z, S z)_n⟩)`. -/
theorem pressure_deriv (N : Network) : ConvexOn ℝ Set.univ (fun u : ℝ => pressure u 0 N) ∧
    ∀ u : ℝ, HasDerivAt (fun u : ℝ => pressure u 0 N) (u / 2 *
      (1 - annMean u N fun ρ : Fin 2 → Spin N => quad N N.S (spinProd N (ρ 0) (ρ 1)))) u := by
  have hn := N_pos N
  obtain ⟨hconv, hder⟩ := logSum_factor_deriv (Finset.univ_nonempty (α := Unit → Spin N)) (coef 1 N)
  have hco : ∀ u : ℝ, (fun c e => u * coef (I := Unit) 1 N c e) = coef u N := by
    intro u; funext c e; rw [← coef_mul, mul_one]
  have hpr : ∀ u : ℝ, pressure u 0 N = (∫ g, logSum Finset.univ
      (fun c e => u * coef (I := Unit) 1 N c e) 0 g ∂stdG (Site N × Site N)) * (N.n : ℝ)⁻¹ := by
    intro u; rw [pressure_eq, hco, div_eq_mul_inv]
  refine ⟨?_, fun u => ?_⟩
  · have h := hconv.smul (inv_nonneg.mpr hn.le)
    refine h.congr fun u _ => ?_
    simp only [smul_eq_mul]
    rw [hpr, mul_comm]
  · have h := (hder u).mul_const (N.n : ℝ)⁻¹
    rw [show (fun u => pressure u 0 N) = _ from funext hpr]
    convert h using 1
    -- the covariance form
    have hform : ∀ c d : Unit → Spin N, ∑ e, coef 1 N c e * (coef 1 N c e - coef 1 N d e) =
        N.n / 2 * (1 - quad N N.S (spinProd N (c ()) (d ()))) := by
      intro c d
      have h1 := pairSum_form 1 N N.symm c c
      have h2 := pairSum_form 1 N N.symm c d
      have hq : quad N N.S (spinProd N (c ()) (c ())) = 1 := by
        have h3 : spinProd N (c ()) (c ()) = fun _ => 1 := funext fun x => signVal_sq _
        rw [h3]
        simp [quad, act, N.row, avg, hn.ne']
      simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at h1 h2
      rw [hq] at h1
      calc _ = ∑ e : Site N × Site N, N.S e.1 e.2 * (pairSum 1 N c e * pairSum 1 N c e) -
            ∑ e : Site N × Site N, N.S e.1 e.2 * (pairSum 1 N c e * pairSum 1 N d e) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            unfold coef
            have := Real.mul_self_sqrt (N.nonneg e.1 e.2)
            calc _ = (Real.sqrt (N.S e.1 e.2) * Real.sqrt (N.S e.1 e.2)) *
                  (pairSum 1 N c e * (pairSum 1 N c e - pairSum 1 N d e)) := by ring
              _ = _ := by rw [this]; ring
        _ = _ := by rw [h1, h2]; ring
    have hmean : ∫ g, tilt2 Finset.univ (fun c e => u * coef (I := Unit) 1 N c e) 0
        (fun c d => ∑ e, coef 1 N c e * (coef 1 N c e - coef 1 N d e)) g ∂stdG (Site N × Site N) =
        N.n / 2 * (1 - annMean u N fun ρ : Fin 2 → Spin N =>
          quad N N.S (spinProd N (ρ 0) (ρ 1))) := by
      have h1 : annMean u N (fun ρ : Fin 2 → Spin N =>
          N.n / 2 * (1 + -1 * quad N N.S (spinProd N (ρ 0) (ρ 1)))) =
          N.n / 2 * (1 - annMean u N fun ρ : Fin 2 → Spin N =>
            quad N N.S (spinProd N (ρ 0) (ρ 1))) := by
        rw [annMean_mul, annMean_add, annMean_const, annMean_mul]; ring
      rw [← h1]
      unfold annMean
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp only [hform]
      unfold tilt2
      rw [hco]
      have hZ : ∑ c : Unit → Spin N, wt (coef u N) 0 g c = ∑ τ, Real.exp (energy u N g τ) := by
        simp only [← boltz_eq]; rw [sum_boltz]; simp
      rw [hZ, Finset.sum_div]
      have hw : ∀ c : Unit → Spin N, wt (coef u N) 0 g c = Real.exp (energy u N g (c ())) := by
        intro c; rw [← boltz_eq]; simp [boltz]
      simp only [hw]
      rw [← Equiv.sum_comp (finTwoArrowEquiv (Spin N)).symm, Fintype.sum_prod_type,
        ← Equiv.sum_comp (Equiv.funUnique Unit (Spin N)).symm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_div, ← Equiv.sum_comp (Equiv.funUnique Unit (Spin N)).symm]
      refine Finset.sum_congr rfl fun ρ' _ => ?_
      simp only [gibbsN, Fin.prod_univ_two, gibbs, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Equiv.funUnique_symm_apply, uniqueElim_const]
      field_simp
      ring
    rw [hmean]
    field_simp

end SpinGlass
