-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RegIntegral

/-! Gaussian integrals of tame functions. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {f : (ι → ℝ) → ℝ}

private lemma pi_eq_sum_single {σ : Type} [Fintype σ] [DecidableEq σ] (v : σ → ℝ) :
    v = ∑ γ : σ, v γ • Pi.single γ (1 : ℝ) := by
  ext δ
  simp [Finset.sum_apply, Pi.single_apply]

private lemma fderiv_eq_sum_pd {σ : Type} [Fintype σ] [DecidableEq σ]
    (g : (σ → ℝ) → ℝ) (x v : σ → ℝ) :
    fderiv ℝ g x v = ∑ γ : σ, v γ * pd γ g x := by
  conv_lhs => rw [pi_eq_sum_single v]
  simp [map_sum, map_smul, smul_eq_mul, pd]

private lemma mvt_segment {σ : Type} [Fintype σ] [DecidableEq σ]
    {g : (σ → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) (a b : σ → ℝ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      g b - g a = ∑ γ : σ, (b γ - a γ) * pd γ g (a + c • (b - a)) := by
  let φ : ℝ → ℝ := fun t => g (a + t • (b - a))
  have hφ : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ g (a + t • (b - a)) (b - a)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => a + s • (b - a)) (b - a) t := by
      simpa using (hasDerivAt_id t).smul_const (b - a)
    exact (hg.differentiable (by simp) (a + t • (b - a))).hasFDerivAt.comp_hasDerivAt t h1
  have hdiff : Differentiable ℝ φ := fun t => (hφ t).differentiableAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ zero_lt_one
    hdiff.continuous.continuousOn hdiff.differentiableOn
  refine ⟨c, hc, ?_⟩
  have h1 : φ 1 = g b := by simp [φ]
  have h0 : φ 0 = g a := by simp [φ]
  rw [← h1, ← h0]
  have hd : deriv φ c = fderiv ℝ g (a + c • (b - a)) (b - a) := (hφ c).deriv
  rw [sub_zero, div_one] at hslope
  rw [← hslope, hd, fderiv_eq_sum_pd]
  rfl

private lemma pd_sub {σ : Type} [Fintype σ] [DecidableEq σ] {g₁ g₂ : (σ → ℝ) → ℝ}
    (h₁ : ContDiff ℝ 1 g₁) (h₂ : ContDiff ℝ 1 g₂) (α : σ) (y : σ → ℝ) :
    pd α (fun x => g₁ x - g₂ x) y = pd α g₁ y - pd α g₂ y := by
  have hsub : ContDiff ℝ 1 (fun x => g₁ x - g₂ x) := h₁.sub h₂
  have h12 : (fun x => (g₁ x - g₂ x) + g₂ x) = g₁ := by ext x; ring
  have hpd := pd_add hsub h₂ α y
  rw [h12] at hpd
  linarith

private lemma pd_div_global {σ : Type} [Fintype σ] [DecidableEq σ] {g₁ g₂ : (σ → ℝ) → ℝ}
    (h₁ : ContDiff ℝ 1 g₁) (h₂ : ContDiff ℝ 1 g₂) (hne : ∀ x, g₂ x ≠ 0) (α : σ) (y : σ → ℝ) :
    pd α (fun x => g₁ x / g₂ x) y =
      pd α g₁ y / g₂ y - (g₁ y / g₂ y) * (pd α g₂ y / g₂ y) := by
  have hq : ContDiff ℝ 1 (fun x => g₁ x / g₂ x) := h₁.div h₂ hne
  have hmul : (fun x => (g₁ x / g₂ x) * g₂ x) = g₁ := by
    ext x; exact div_mul_cancel₀ _ (hne x)
  have hpd := pd_mul hq h₂ α y
  rw [hmul] at hpd
  have hy := hne y
  apply mul_right_cancel₀ hy
  have h1 : pd α (fun x => g₁ x / g₂ x) y * g₂ y = pd α g₁ y - (g₁ y / g₂ y) * pd α g₂ y := by
    linarith
  rw [h1, sub_mul, div_mul_cancel₀ _ hy, mul_assoc, div_mul_cancel₀ _ hy]

private lemma pd_log_pos {σ : Type} [Fintype σ] [DecidableEq σ] {g : (σ → ℝ) → ℝ}
    (hg : ContDiff ℝ 1 g) (hpos : ∀ x, 0 < g x) (α : σ) (y : σ → ℝ) :
    pd α (fun x => Real.log (g x)) y = (g y)⁻¹ * pd α g y := by
  have hlog : ContDiff ℝ 1 (fun x => Real.log (g x)) := hg.log fun x => (hpos x).ne'
  have hpd := pd_exp hlog α y
  have hexp : (fun x => Real.exp (Real.log (g x))) = g := by
    ext x; exact Real.exp_log (hpos x)
  rw [hexp, Real.exp_log (hpos y)] at hpd
  rw [hpd, inv_mul_cancel_left₀ (hpos y).ne']

private lemma Grow.nonneg {σ : Type} [Fintype σ] {W : Finset σ} {g : (σ → ℝ) → ℝ}
    {C : ℝ} (hC : ∀ y, |g y| ≤ C * Real.exp (C * ∑ α ∈ W, |y α|)) : 0 ≤ C := by
  have h0 := hC 0
  simp at h0
  linarith [abs_nonneg (g 0)]

private lemma grow_empty_of_bound {σ : Type} [Fintype σ] {g : (σ → ℝ) → ℝ}
    (C : ℝ) (h : ∀ y, |g y| ≤ C) : Grow (∅ : Finset σ) g :=
  ⟨C, fun y => by simpa using h y⟩

private lemma Grow.add {σ : Type} [Fintype σ] {W : Finset σ} {g₁ g₂ : (σ → ℝ) → ℝ}
    (h₁ : Grow W g₁) (h₂ : Grow W g₂) : Grow W (fun y => g₁ y + g₂ y) := by
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  have hC₁0 : 0 ≤ C₁ := Grow.nonneg hC₁
  have hC₂0 : 0 ≤ C₂ := Grow.nonneg hC₂
  refine ⟨C₁ + C₂, fun y => ?_⟩
  set S := ∑ α ∈ W, |y α|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he₁ : Real.exp (C₁ * S) ≤ Real.exp ((C₁ + C₂) * S) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have he₂ : Real.exp (C₂ * S) ≤ Real.exp ((C₁ + C₂) * S) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc |g₁ y + g₂ y|
      ≤ |g₁ y| + |g₂ y| := abs_add_le _ _
    _ ≤ C₁ * Real.exp (C₁ * S) + C₂ * Real.exp (C₂ * S) := add_le_add (hC₁ y) (hC₂ y)
    _ ≤ C₁ * Real.exp ((C₁ + C₂) * S) + C₂ * Real.exp ((C₁ + C₂) * S) :=
        add_le_add (mul_le_mul_of_nonneg_left he₁ hC₁0) (mul_le_mul_of_nonneg_left he₂ hC₂0)
    _ = (C₁ + C₂) * Real.exp ((C₁ + C₂) * S) := by ring

private lemma Grow.sub {σ : Type} [Fintype σ] {W : Finset σ} {g₁ g₂ : (σ → ℝ) → ℝ}
    (h₁ : Grow W g₁) (h₂ : Grow W g₂) : Grow W (fun y => g₁ y - g₂ y) := by
  have h₂' : Grow W (fun y => -g₂ y) := by
    obtain ⟨C, hC⟩ := h₂
    exact ⟨C, fun y => by simpa [abs_neg] using hC y⟩
  simpa [sub_eq_add_neg] using h₁.add h₂'

private lemma Grow.mul {σ : Type} [Fintype σ] {W : Finset σ} {g₁ g₂ : (σ → ℝ) → ℝ}
    (h₁ : Grow W g₁) (h₂ : Grow W g₂) : Grow W (fun y => g₁ y * g₂ y) := by
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  have hC₁0 : 0 ≤ C₁ := Grow.nonneg hC₁
  have hC₂0 : 0 ≤ C₂ := Grow.nonneg hC₂
  refine ⟨(C₁ + 1) * (C₂ + 1), fun y => ?_⟩
  set S := ∑ α ∈ W, |y α|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [abs_mul]
  calc |g₁ y| * |g₂ y|
      ≤ (C₁ * Real.exp (C₁ * S)) * (C₂ * Real.exp (C₂ * S)) :=
        mul_le_mul (hC₁ y) (hC₂ y) (abs_nonneg _) (mul_nonneg hC₁0 (Real.exp_pos _).le)
    _ = (C₁ * C₂) * Real.exp ((C₁ + C₂) * S) := by
        rw [add_mul, Real.exp_add]; ring
    _ ≤ ((C₁ + 1) * (C₂ + 1)) * Real.exp (((C₁ + 1) * (C₂ + 1)) * S) := by
        apply mul_le_mul
        · nlinarith
        · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by nlinarith) hS)
        · exact (Real.exp_pos _).le
        · exact mul_nonneg (by linarith) (by linarith)

private lemma RegN.of_succ {σ : Type} [Fintype σ] [DecidableEq σ] {W : Finset σ}
    {n : ℕ} {g : (σ → ℝ) → ℝ} (hg : RegN W (n + 1) g) : RegN W n g := by
  induction n generalizing g with
  | zero => exact ⟨hg.1.continuous, hg.2.1⟩
  | succ n ih => exact ⟨hg.1, hg.2.1, fun α => ih (hg.2.2 α)⟩

private lemma RegN.add {σ : Type} [Fintype σ] [DecidableEq σ] {W : Finset σ}
    {n : ℕ} {g₁ g₂ : (σ → ℝ) → ℝ} (h₁ : RegN W n g₁) (h₂ : RegN W n g₂) :
    RegN W n (fun y => g₁ y + g₂ y) := by
  induction n generalizing g₁ g₂ with
  | zero => exact ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
  | succ n ih =>
    refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun α => ?_⟩
    have heq : pd α (fun y => g₁ y + g₂ y) = fun y => pd α g₁ y + pd α g₂ y := by
      ext y; exact pd_add h₁.1 h₂.1 α y
    rw [heq]
    exact ih (h₁.2.2 α) (h₂.2.2 α)

private lemma RegN.sub {σ : Type} [Fintype σ] [DecidableEq σ] {W : Finset σ}
    {n : ℕ} {g₁ g₂ : (σ → ℝ) → ℝ} (h₁ : RegN W n g₁) (h₂ : RegN W n g₂) :
    RegN W n (fun y => g₁ y - g₂ y) := by
  induction n generalizing g₁ g₂ with
  | zero => exact ⟨h₁.1.sub h₂.1, h₁.2.sub h₂.2⟩
  | succ n ih =>
    refine ⟨h₁.1.sub h₂.1, h₁.2.1.sub h₂.2.1, fun α => ?_⟩
    have heq : pd α (fun y => g₁ y - g₂ y) = fun y => pd α g₁ y - pd α g₂ y := by
      ext y; exact pd_sub h₁.1 h₂.1 α y
    rw [heq]
    exact ih (h₁.2.2 α) (h₂.2.2 α)

private lemma RegN.mul {σ : Type} [Fintype σ] [DecidableEq σ] {W : Finset σ}
    {n : ℕ} {g₁ g₂ : (σ → ℝ) → ℝ} (h₁ : RegN W n g₁) (h₂ : RegN W n g₂) :
    RegN W n (fun y => g₁ y * g₂ y) := by
  induction n generalizing g₁ g₂ with
  | zero => exact ⟨h₁.1.mul h₂.1, h₁.2.mul h₂.2⟩
  | succ n ih =>
    refine ⟨h₁.1.mul h₂.1, h₁.2.1.mul h₂.2.1, fun α => ?_⟩
    have heq : pd α (fun y => g₁ y * g₂ y) = fun y => pd α g₁ y * g₂ y + g₁ y * pd α g₂ y := by
      ext y; exact pd_mul h₁.1 h₂.1 α y
    rw [heq]
    exact (ih (h₁.2.2 α) h₂.of_succ).add (ih h₁.of_succ (h₂.2.2 α))

private lemma sum_disjSum_empty_univ (x : ι ⊕ κ → ℝ) :
    ∑ γ ∈ (∅ : Finset ι).disjSum (Finset.univ : Finset κ), |x γ| = ∑ β : κ, |x (Sum.inr β)| := by
  symm
  refine Finset.sum_bij (fun β _ => Sum.inr β) ?_ ?_ ?_ ?_
  · intro β _; simp
  · intro β₁ _ β₂ _ h; exact Sum.inr.inj h
  · intro γ hγ
    cases γ with
    | inl α => simp at hγ
    | inr β => exact ⟨β, Finset.mem_univ β, rfl⟩
  · intro β _; rfl

private lemma finset_prod_le_prod {τ : Type} (s : Finset τ) {f g : τ → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  suffices h : 0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i from h.2
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hfn, hle⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨mul_nonneg hfa hfn, mul_le_mul hfga hle hfn (le_trans hfa hfga)⟩

private lemma tame_finset_prod {σ τ : Type} [Fintype σ] [DecidableEq σ]
    (s : Finset τ) (g : τ → (σ → ℝ) → ℝ) (hg : ∀ i ∈ s, Tame (g i)) :
    Tame (fun y => ∏ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (reg_const (W := Finset.univ) (1 : ℝ))
  | insert a s ha ih =>
    have h1 : Tame (g a) := hg a (Finset.mem_insert_self a s)
    have h2 : Tame (fun y => ∏ i ∈ s, g i y) :=
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have heq : (fun y => ∏ i ∈ insert a s, g i y) =
        fun y => g a y * ∏ i ∈ s, g i y := by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    exact h1.mul h2

private lemma integrable_exp_abs_sum (c : ℝ) :
    Integrable (fun z : κ → ℝ => Real.exp (c * ∑ β : κ, |z β|)) (stdG κ) := by
  let a : ℝ := |c|
  let dom : (κ → ℝ) → ℝ := fun z => ∏ β : κ, (Real.exp (a * z β) + Real.exp (-a * z β))
  have hdom_tame : Tame dom := by
    refine tame_finset_prod Finset.univ
      (fun β z => Real.exp (a * z β) + Real.exp (-a * z β)) fun β _ => ?_
    exact (((mild_coord (W := (∅ : Finset κ)) β).const_mul a).exp_tame).add
      (((mild_coord (W := (∅ : Finset κ)) β).const_mul (-a)).exp_tame)
  have hmeas : AEStronglyMeasurable (fun z : κ → ℝ => Real.exp (c * ∑ β : κ, |z β|)) (stdG κ) :=
    (Real.continuous_exp.comp
      (continuous_const.mul
        (continuous_finset_sum _ fun β _ => continuous_abs.comp (continuous_apply β)))).aestronglyMeasurable
  refine hdom_tame.integrable.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hS : 0 ≤ ∑ β : κ, |z β| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc Real.exp (c * ∑ β : κ, |z β|)
      ≤ Real.exp (a * ∑ β : κ, |z β|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self c) hS)
    _ = ∏ β : κ, Real.exp (a * |z β|) := by
        rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ dom z := by
        refine finset_prod_le_prod Finset.univ (fun β _ => (Real.exp_pos _).le) fun β _ => ?_
        rcases le_total 0 (z β) with h | h
        · rw [abs_of_nonneg h]
          linarith [Real.exp_pos (-a * z β)]
        · have heq : a * |z β| = -a * z β := by rw [abs_of_nonpos h]; ring
          rw [heq]
          linarith [Real.exp_pos (a * z β)]

private lemma integral_pos_of_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hpos : ∀ x, 0 < g x) (hg : Integrable g μ) :
    0 < ∫ x, g x ∂μ := by
  have hnn : 0 ≤ ∫ x, g x ∂μ := integral_nonneg fun x => (hpos x).le
  refine lt_of_le_of_ne hnn fun h0 => ?_
  have hae : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg (fun x => (hpos x).le) hg).mp h0.symm
  have hmem : ∀ᵐ x ∂μ, g x = 0 := hae
  rw [ae_iff] at hmem
  have hset : {x | ¬ g x = 0} = Set.univ := Set.eq_univ_of_forall fun x => (hpos x).ne'
  rw [hset, measure_univ] at hmem
  exact one_ne_zero hmem

private lemma tame_slice {G : (ι ⊕ κ → ℝ) → ℝ} (hG : Tame G) (y : ι → ℝ) :
    Tame (fun z => G (Sum.elim y z)) := by
  let A : κ → (ι ⊕ κ) → ℝ := fun β γ => match γ with
    | Sum.inl _ => 0
    | Sum.inr β' => if β = β' then 1 else 0
  have heq : (fun z => G (Sum.elim y z)) = fun z => G (affine A (Sum.elim y 0) z) := by
    ext z
    congr 1
    ext γ
    cases γ with
    | inl α => simp [affine, A]
    | inr β' => simp [affine, A, ite_mul]
  rw [heq]
  exact hG.comp_affine A (Sum.elim y 0)

private lemma tame_integral {H : (ι ⊕ κ → ℝ) → ℝ} (hH : Tame H) :
    Tame (fun y => ∫ z, H (Sum.elim y z) ∂stdG κ) ∧
    ∀ α y, pd α (fun y => ∫ z, H (Sum.elim y z) ∂stdG κ) y =
      ∫ z, pd (Sum.inl α) H (Sum.elim y z) ∂stdG κ := by
  have huniv : (Finset.univ : Finset ι).disjSum (Finset.univ : Finset κ) = Finset.univ := by
    ext x; cases x <;> simp
  exact reg_integral (W := Finset.univ) (by rwa [huniv])

private lemma exists_z_bound {F : (ι ⊕ κ → ℝ) → ℝ}
    (hF : Mild ((∅ : Finset ι).disjSum Finset.univ) F)
    (hb : ∀ β : κ, ∃ C, ∀ x, |pd (Sum.inr β) F x| ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y z, |F (Sum.elim y z) - F (Sum.elim y 0)| ≤ C * ∑ β : κ, |z β| := by
  choose c hc using hb
  let C : ℝ := ∑ β : κ, max 0 (c β)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hCb : ∀ β x, |pd (Sum.inr β) F x| ≤ C := fun β x =>
    calc |pd (Sum.inr β) F x|
        ≤ c β := hc β x
      _ ≤ max 0 (c β) := le_max_right _ _
      _ ≤ C := Finset.single_le_sum (fun b _ => le_max_left 0 (c b)) (Finset.mem_univ β)
  refine ⟨C, hC0, fun y z => ?_⟩
  let x₀ : ι ⊕ κ → ℝ := Sum.elim y 0
  let x₁ : ι ⊕ κ → ℝ := Sum.elim y z
  obtain ⟨t, _, hdiff⟩ := mvt_segment hF.1 x₀ x₁
  change |F x₁ - F x₀| ≤ C * ∑ β : κ, |z β|
  rw [hdiff, Fintype.sum_sum_type]
  have hzero : ∑ α : ι, (x₁ (Sum.inl α) - x₀ (Sum.inl α)) *
      pd (Sum.inl α) F (x₀ + t • (x₁ - x₀)) = 0 := by
    simp [x₀, x₁]
  rw [hzero, zero_add]
  calc |∑ β : κ, (x₁ (Sum.inr β) - x₀ (Sum.inr β)) * pd (Sum.inr β) F (x₀ + t • (x₁ - x₀))|
      ≤ ∑ β : κ, |(x₁ (Sum.inr β) - x₀ (Sum.inr β)) * pd (Sum.inr β) F (x₀ + t • (x₁ - x₀))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ β : κ, |z β| * |pd (Sum.inr β) F (x₀ + t • (x₁ - x₀))| := by
        refine Finset.sum_congr rfl fun β _ => ?_
        have hsub : x₁ (Sum.inr β) - x₀ (Sum.inr β) = z β := by simp [x₀, x₁]
        rw [hsub, abs_mul]
    _ ≤ ∑ β : κ, |z β| * C :=
        Finset.sum_le_sum fun β _ =>
          mul_le_mul_of_nonneg_left (hCb β _) (abs_nonneg _)
    _ = C * ∑ β : κ, |z β| := by
        rw [← Finset.sum_mul, mul_comm]

private lemma exists_y_bound {F : (ι ⊕ κ → ℝ) → ℝ}
    (hF : Mild ((∅ : Finset ι).disjSum Finset.univ) F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |F (Sum.elim y 0) - F (Sum.elim 0 0)| ≤ C * ∑ α : ι, |y α| := by
  have hbound : ∀ α : ι, ∃ C, ∀ x : ι ⊕ κ → ℝ, (∀ β, x (Sum.inr β) = 0) →
      |pd (Sum.inl α) F x| ≤ C := fun α => by
    obtain ⟨C, hC⟩ := (hF.2 (Sum.inl α)).grow
    refine ⟨C, fun x hx => ?_⟩
    have h := hC x
    rw [sum_disjSum_empty_univ] at h
    have hz : ∑ β : κ, |x (Sum.inr β)| = 0 :=
      Finset.sum_eq_zero fun β _ => by simp [hx β]
    simpa [hz] using h
  choose c hc using hbound
  let C : ℝ := ∑ α : ι, max 0 (c α)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hCa : ∀ α x, (∀ β, x (Sum.inr β) = 0) → |pd (Sum.inl α) F x| ≤ C := fun α x hx =>
    calc |pd (Sum.inl α) F x|
        ≤ c α := hc α x hx
      _ ≤ max 0 (c α) := le_max_right _ _
      _ ≤ C := Finset.single_le_sum (fun a _ => le_max_left 0 (c a)) (Finset.mem_univ α)
  refine ⟨C, hC0, fun y => ?_⟩
  let x₀ : ι ⊕ κ → ℝ := Sum.elim 0 0
  let x₁ : ι ⊕ κ → ℝ := Sum.elim y 0
  obtain ⟨t, _, hdiff⟩ := mvt_segment hF.1 x₀ x₁
  change |F x₁ - F x₀| ≤ C * ∑ α : ι, |y α|
  rw [hdiff, Fintype.sum_sum_type]
  have hzero : ∑ β : κ, (x₁ (Sum.inr β) - x₀ (Sum.inr β)) *
      pd (Sum.inr β) F (x₀ + t • (x₁ - x₀)) = 0 := by
    simp [x₀, x₁]
  rw [hzero, add_zero]
  have hpt : ∀ β : κ, (x₀ + t • (x₁ - x₀)) (Sum.inr β) = 0 := by
    intro β; simp [x₀, x₁]
  calc |∑ α : ι, (x₁ (Sum.inl α) - x₀ (Sum.inl α)) * pd (Sum.inl α) F (x₀ + t • (x₁ - x₀))|
      ≤ ∑ α : ι, |(x₁ (Sum.inl α) - x₀ (Sum.inl α)) * pd (Sum.inl α) F (x₀ + t • (x₁ - x₀))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ α : ι, |y α| * |pd (Sum.inl α) F (x₀ + t • (x₁ - x₀))| := by
        refine Finset.sum_congr rfl fun α _ => ?_
        have hsub : x₁ (Sum.inl α) - x₀ (Sum.inl α) = y α := by simp [x₀, x₁]
        rw [hsub, abs_mul]
    _ ≤ ∑ α : ι, |y α| * C :=
        Finset.sum_le_sum fun α _ =>
          mul_le_mul_of_nonneg_left (hCa α _ hpt) (abs_nonneg _)
    _ = C * ∑ α : ι, |y α| := by
        rw [← Finset.sum_mul, mul_comm]

private lemma grow_exp_F {F : (ι ⊕ κ → ℝ) → ℝ}
    (hF : Mild ((∅ : Finset ι).disjSum Finset.univ) F)
    (hb : ∀ β : κ, ∃ C, ∀ x, |pd (Sum.inr β) F x| ≤ C) :
    Grow Finset.univ (fun x => Real.exp (F x)) := by
  obtain ⟨C₁, _, hC₁⟩ := exists_z_bound hF hb
  obtain ⟨C₂, _, hC₂⟩ := exists_y_bound hF
  let M : ℝ := max (Real.exp |F (Sum.elim 0 0)|) (max C₁ C₂)
  have hM₁ : C₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₂ : C₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMe : Real.exp |F (Sum.elim 0 0)| ≤ M := le_max_left _ _
  refine ⟨M, fun x => ?_⟩
  let y : ι → ℝ := x ∘ Sum.inl
  let z : κ → ℝ := x ∘ Sum.inr
  have hx : Sum.elim y z = x := by
    ext γ; cases γ <;> rfl
  have hz := hC₁ y z
  have hy := hC₂ y
  have hF_le : F x ≤ |F (Sum.elim 0 0)| + C₂ * ∑ α : ι, |y α| + C₁ * ∑ β : κ, |z β| := by
    rw [← hx]
    have h1 : F (Sum.elim y z) - F (Sum.elim y 0) ≤ C₁ * ∑ β : κ, |z β| :=
      le_trans (le_abs_self _) hz
    have h2 : F (Sum.elim y 0) - F (Sum.elim 0 0) ≤ C₂ * ∑ α : ι, |y α| :=
      le_trans (le_abs_self _) hy
    have h3 : F (Sum.elim 0 0) ≤ |F (Sum.elim 0 0)| := le_abs_self _
    linarith
  have hsum : ∑ γ : ι ⊕ κ, |x γ| = (∑ α : ι, |y α|) + ∑ β : κ, |z β| := by
    rw [Fintype.sum_sum_type]; rfl
  have hlin : C₂ * ∑ α : ι, |y α| + C₁ * ∑ β : κ, |z β| ≤ M * ∑ γ ∈ Finset.univ, |x γ| := by
    rw [hsum, mul_add]
    have hsy : 0 ≤ ∑ α : ι, |y α| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsz : 0 ≤ ∑ β : κ, |z β| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact add_le_add (mul_le_mul_of_nonneg_right hM₂ hsy) (mul_le_mul_of_nonneg_right hM₁ hsz)
  rw [abs_of_pos (Real.exp_pos _)]
  calc Real.exp (F x)
      ≤ Real.exp (|F (Sum.elim 0 0)| + (C₂ * ∑ α : ι, |y α| + C₁ * ∑ β : κ, |z β|)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp |F (Sum.elim 0 0)| * Real.exp (C₂ * ∑ α : ι, |y α| + C₁ * ∑ β : κ, |z β|) :=
        Real.exp_add _ _
    _ ≤ M * Real.exp (M * ∑ γ ∈ Finset.univ, |x γ|) :=
        mul_le_mul hMe (Real.exp_le_exp.mpr hlin) (Real.exp_pos _).le
          (le_trans (Real.exp_pos _).le hMe)

private lemma tame_mul_exp_F {F : (ι ⊕ κ → ℝ) → ℝ}
    (hF : Mild ((∅ : Finset ι).disjSum Finset.univ) F)
    (hb : ∀ β : κ, ∃ C, ∀ x, |pd (Sum.inr β) F x| ≤ C) :
    ∀ n : ℕ, ∀ h : (ι ⊕ κ → ℝ) → ℝ, Tame h →
      RegN Finset.univ n (fun x => h x * Real.exp (F x)) := by
  have hexp_grow : Grow Finset.univ (fun x => Real.exp (F x)) := grow_exp_F hF hb
  intro n
  induction n with
  | zero =>
    intro h hh
    exact ⟨(hh 0).1.mul (Real.continuous_exp.comp hF.1.continuous), hh.grow.mul hexp_grow⟩
  | succ n ih =>
    intro h hh
    have hexp_cd : ContDiff ℝ 1 (fun x => Real.exp (F x)) := hF.1.exp
    refine ⟨(hh.contDiff 1).mul hexp_cd, hh.grow.mul hexp_grow, fun γ => ?_⟩
    have heq : pd γ (fun x => h x * Real.exp (F x)) =
        fun x => (pd γ h x + h x * pd γ F x) * Real.exp (F x) := by
      ext x
      rw [pd_mul (hh.contDiff 1) hexp_cd γ x, pd_exp hF.1 γ x]
      ring
    rw [heq]
    exact ih _ ((hh.pd γ).add (hh.mul ((hF.2 γ).mono (Finset.subset_univ _))))

private lemma tame_exp_F {F : (ι ⊕ κ → ℝ) → ℝ}
    (hF : Mild ((∅ : Finset ι).disjSum Finset.univ) F)
    (hb : ∀ β : κ, ∃ C, ∀ x, |pd (Sum.inr β) F x| ≤ C) :
    Tame (fun x => Real.exp (F x)) := by
  intro n
  simpa using tame_mul_exp_F hF hb n (fun _ => 1) (reg_const 1)

private lemma exp_integral_lower {F : (ι ⊕ κ → ℝ) → ℝ}
    (hF : Mild ((∅ : Finset ι).disjSum Finset.univ) F)
    (hb : ∀ β : κ, ∃ C, ∀ x, |pd (Sum.inr β) F x| ≤ C)
    {C₁ : ℝ} (hC₁ : ∀ y z, |F (Sum.elim y z) - F (Sum.elim y 0)| ≤ C₁ * ∑ β : κ, |z β|)
    (y : ι → ℝ) :
    Real.exp (F (Sum.elim y 0)) * (∫ z : κ → ℝ, Real.exp (-C₁ * ∑ β : κ, |z β|) ∂stdG κ) ≤
      ∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ := by
  have hI : Integrable (fun z : κ → ℝ => Real.exp (-C₁ * ∑ β : κ, |z β|)) (stdG κ) :=
    integrable_exp_abs_sum (κ := κ) (-C₁)
  have hF_int : Integrable (fun z => Real.exp (F (Sum.elim y z))) (stdG κ) :=
    (tame_slice (tame_exp_F hF hb) y).integrable
  rw [← integral_const_mul]
  refine integral_mono (hI.const_mul _) hF_int fun z => ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : -(F (Sum.elim y z) - F (Sum.elim y 0)) ≤ C₁ * ∑ β : κ, |z β| :=
    le_trans (neg_le_abs _) (hC₁ y z)
  rw [neg_mul]
  linarith

private lemma exp_integral_pos {F : (ι ⊕ κ → ℝ) → ℝ}
    (hF : Mild ((∅ : Finset ι).disjSum Finset.univ) F)
    (hb : ∀ β : κ, ∃ C, ∀ x, |pd (Sum.inr β) F x| ≤ C) (y : ι → ℝ) :
    0 < ∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ := by
  obtain ⟨C₁, _, hC₁⟩ := exists_z_bound hF hb
  have hI_pos : 0 < ∫ z : κ → ℝ, Real.exp (-C₁ * ∑ β : κ, |z β|) ∂stdG κ :=
    integral_pos_of_pos (fun _ => Real.exp_pos _) (integrable_exp_abs_sum (κ := κ) (-C₁))
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hI_pos) (exp_integral_lower hF hb hC₁ y)

private lemma grow_empty_ratio {F : (ι ⊕ κ → ℝ) → ℝ}
    (hF : Mild ((∅ : Finset ι).disjSum Finset.univ) F)
    (hb : ∀ β : κ, ∃ C, ∀ x, |pd (Sum.inr β) F x| ≤ C)
    (G : (ι ⊕ κ → ℝ) → ℝ) (hG : Reg ((∅ : Finset ι).disjSum Finset.univ) G) :
    Grow (∅ : Finset ι) (fun y =>
      (∫ z, G (Sum.elim y z) * Real.exp (F (Sum.elim y z)) ∂stdG κ) /
        ∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ) := by
  obtain ⟨C₁, _, hC₁⟩ := exists_z_bound hF hb
  obtain ⟨C_G, hC_G⟩ := hG.grow
  have hC_G0 : 0 ≤ C_G := Grow.nonneg hC_G
  let I_pos : ℝ := ∫ z : κ → ℝ, Real.exp (-C₁ * ∑ β : κ, |z β|) ∂stdG κ
  have hI_pos : 0 < I_pos :=
    integral_pos_of_pos (fun _ => Real.exp_pos _) (integrable_exp_abs_sum (κ := κ) (-C₁))
  let J : ℝ := ∫ z : κ → ℝ, Real.exp ((C_G + C₁) * ∑ β : κ, |z β|) ∂stdG κ
  have hJ_int : Integrable (fun z : κ → ℝ => Real.exp ((C_G + C₁) * ∑ β : κ, |z β|)) (stdG κ) :=
    integrable_exp_abs_sum (κ := κ) (C_G + C₁)
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => (Real.exp_pos _).le
  have hGE_tame : Tame (fun x => G x * Real.exp (F x)) :=
    (hG.mono (Finset.subset_univ _)).mul (tame_exp_F hF hb)
  refine grow_empty_of_bound ((C_G * J) / I_pos) fun y => ?_
  have hlower : Real.exp (F (Sum.elim y 0)) * I_pos ≤
      ∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ :=
    exp_integral_lower hF hb hC₁ y
  have hN_pos : 0 < ∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hI_pos) hlower
  have hGE_int : Integrable (fun z => G (Sum.elim y z) * Real.exp (F (Sum.elim y z))) (stdG κ) :=
    (tame_slice hGE_tame y).integrable
  have hGE_abs_int : Integrable (fun z => |G (Sum.elim y z) * Real.exp (F (Sum.elim y z))|) (stdG κ) := by
    simpa only [Real.norm_eq_abs] using hGE_int.norm
  have hupper : |∫ z, G (Sum.elim y z) * Real.exp (F (Sum.elim y z)) ∂stdG κ| ≤
      Real.exp (F (Sum.elim y 0)) * (C_G * J) := by
    calc |∫ z, G (Sum.elim y z) * Real.exp (F (Sum.elim y z)) ∂stdG κ|
        ≤ ∫ z, |G (Sum.elim y z) * Real.exp (F (Sum.elim y z))| ∂stdG κ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := stdG κ)
              (fun z => G (Sum.elim y z) * Real.exp (F (Sum.elim y z)))
      _ ≤ ∫ z, (Real.exp (F (Sum.elim y 0)) * C_G) *
            Real.exp ((C_G + C₁) * ∑ β : κ, |z β|) ∂stdG κ := by
          refine integral_mono hGE_abs_int (hJ_int.const_mul _) fun z => ?_
          have hGz : |G (Sum.elim y z)| ≤ C_G * Real.exp (C_G * ∑ β : κ, |z β|) := by
            have h := hC_G (Sum.elim y z)
            rw [sum_disjSum_empty_univ] at h
            simpa using h
          have hFz : Real.exp (F (Sum.elim y z)) ≤
              Real.exp (F (Sum.elim y 0)) * Real.exp (C₁ * ∑ β : κ, |z β|) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have h : F (Sum.elim y z) - F (Sum.elim y 0) ≤ C₁ * ∑ β : κ, |z β| :=
              le_trans (le_abs_self _) (hC₁ y z)
            linarith
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc |G (Sum.elim y z)| * Real.exp (F (Sum.elim y z))
              ≤ (C_G * Real.exp (C_G * ∑ β : κ, |z β|)) *
                  (Real.exp (F (Sum.elim y 0)) * Real.exp (C₁ * ∑ β : κ, |z β|)) :=
                mul_le_mul hGz hFz (Real.exp_pos _).le (mul_nonneg hC_G0 (Real.exp_pos _).le)
            _ = (Real.exp (F (Sum.elim y 0)) * C_G) *
                  Real.exp ((C_G + C₁) * ∑ β : κ, |z β|) := by
                rw [add_mul, Real.exp_add]; ring
      _ = Real.exp (F (Sum.elim y 0)) * (C_G * J) := by
          rw [integral_const_mul, mul_assoc]
  rw [abs_div, abs_of_pos hN_pos, div_le_div_iff₀ hN_pos hI_pos]
  calc |∫ z, G (Sum.elim y z) * Real.exp (F (Sum.elim y z)) ∂stdG κ| * I_pos
      ≤ (Real.exp (F (Sum.elim y 0)) * (C_G * J)) * I_pos :=
        mul_le_mul_of_nonneg_right hupper hI_pos.le
    _ = (C_G * J) * (Real.exp (F (Sum.elim y 0)) * I_pos) := by ring
    _ ≤ (C_G * J) * ∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ :=
        mul_le_mul_of_nonneg_left hlower (mul_nonneg hC_G0 hJ0)

private lemma reg_ratio {F : (ι ⊕ κ → ℝ) → ℝ}
    (hF : Mild ((∅ : Finset ι).disjSum Finset.univ) F)
    (hb : ∀ β : κ, ∃ C, ∀ x, |pd (Sum.inr β) F x| ≤ C)
    (G : (ι ⊕ κ → ℝ) → ℝ) (hG : Reg ((∅ : Finset ι).disjSum Finset.univ) G) :
    Reg (∅ : Finset ι) (fun y =>
      (∫ z, G (Sum.elim y z) * Real.exp (F (Sum.elim y z)) ∂stdG κ) /
        ∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ) := by
  have hexp : Tame (fun x => Real.exp (F x)) := tame_exp_F hF hb
  obtain ⟨hN_tame, hN_pd⟩ := tame_integral hexp
  have hN_pos : ∀ y, 0 < ∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ :=
    exp_integral_pos hF hb
  have hN_ne : ∀ y, (∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ) ≠ 0 :=
    fun y => (hN_pos y).ne'
  suffices h : ∀ n : ℕ, ∀ G : (ι ⊕ κ → ℝ) → ℝ,
      Reg ((∅ : Finset ι).disjSum Finset.univ) G →
      RegN (∅ : Finset ι) n (fun y =>
        (∫ z, G (Sum.elim y z) * Real.exp (F (Sum.elim y z)) ∂stdG κ) /
          ∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ) from fun n => h n G hG
  intro n
  induction n with
  | zero =>
    intro G hG
    have hGE : Tame (fun x => G x * Real.exp (F x)) :=
      (hG.mono (Finset.subset_univ _)).mul hexp
    obtain ⟨hNG_tame, _⟩ := tame_integral hGE
    exact ⟨(hNG_tame 0).1.div (hN_tame 0).1 hN_ne, grow_empty_ratio hF hb G hG⟩
  | succ n ih =>
    intro G hG
    have hGE : Tame (fun x => G x * Real.exp (F x)) :=
      (hG.mono (Finset.subset_univ _)).mul hexp
    obtain ⟨hNG_tame, hNG_pd⟩ := tame_integral hGE
    refine ⟨(hNG_tame.contDiff 1).div (hN_tame.contDiff 1) hN_ne,
      grow_empty_ratio hF hb G hG, fun α => ?_⟩
    let G₁ : (ι ⊕ κ → ℝ) → ℝ := fun x => pd (Sum.inl α) G x + G x * pd (Sum.inl α) F x
    have hG₁ : Reg ((∅ : Finset ι).disjSum Finset.univ) G₁ :=
      (hG.pd (Sum.inl α)).add (hG.mul (hF.2 (Sum.inl α)))
    have hG₂ : Reg ((∅ : Finset ι).disjSum Finset.univ) (pd (Sum.inl α) F) :=
      hF.2 (Sum.inl α)
    have hpd_eq : pd α (fun y =>
        (∫ z, G (Sum.elim y z) * Real.exp (F (Sum.elim y z)) ∂stdG κ) /
          ∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ) =
        fun y =>
          (∫ z, G₁ (Sum.elim y z) * Real.exp (F (Sum.elim y z)) ∂stdG κ) /
            (∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ) -
          ((∫ z, G (Sum.elim y z) * Real.exp (F (Sum.elim y z)) ∂stdG κ) /
            (∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ)) *
          ((∫ z, pd (Sum.inl α) F (Sum.elim y z) * Real.exp (F (Sum.elim y z)) ∂stdG κ) /
            (∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ)) := by
      ext y
      rw [pd_div_global (hNG_tame.contDiff 1) (hN_tame.contDiff 1) hN_ne α y]
      rw [hNG_pd α y, hN_pd α y]
      have h1 : ∀ z, pd (Sum.inl α) (fun x => G x * Real.exp (F x)) (Sum.elim y z) =
          G₁ (Sum.elim y z) * Real.exp (F (Sum.elim y z)) := fun z => by
        rw [pd_mul (hG.contDiff 1) hF.1.exp (Sum.inl α) (Sum.elim y z),
          pd_exp hF.1 (Sum.inl α) (Sum.elim y z)]
        dsimp only [G₁]
        ring
      have h2 : ∀ z, pd (Sum.inl α) (fun x => Real.exp (F x)) (Sum.elim y z) =
          pd (Sum.inl α) F (Sum.elim y z) * Real.exp (F (Sum.elim y z)) := fun z => by
        rw [pd_exp hF.1 (Sum.inl α) (Sum.elim y z), mul_comm]
      simp_rw [h1, h2]
    rw [hpd_eq]
    exact (ih G₁ hG₁).sub ((ih G hG).mul (ih _ hG₂))

/-- The logarithm of an exponential integral has bounded derivatives. -/
theorem mild_logIntegral {F : (ι ⊕ κ → ℝ) → ℝ}
    (hF : Mild ((∅ : Finset ι).disjSum Finset.univ) F)
    (hb : ∀ β : κ, ∃ C, ∀ y, |pd (Sum.inr β) F y| ≤ C) :
    (∀ y, Integrable (fun z => Real.exp (F (Sum.elim y z))) (stdG κ)) ∧
    Mild ∅ (fun y => Real.log (∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ)) ∧
    ∀ α y, pd α (fun y => Real.log (∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ)) y =
      (∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ)⁻¹ *
        ∫ z, Real.exp (F (Sum.elim y z)) * pd (Sum.inl α) F (Sum.elim y z) ∂stdG κ := by
  have hexp : Tame (fun x => Real.exp (F x)) := tame_exp_F hF hb
  obtain ⟨hN_tame, hN_pd⟩ := tame_integral hexp
  have hN_pos : ∀ y, 0 < ∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ :=
    exp_integral_pos hF hb
  have hpd_log : ∀ α y, pd α (fun y => Real.log (∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ)) y =
      (∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ)⁻¹ *
        ∫ z, Real.exp (F (Sum.elim y z)) * pd (Sum.inl α) F (Sum.elim y z) ∂stdG κ := by
    intro α y
    rw [pd_log_pos (hN_tame.contDiff 1) hN_pos α y, hN_pd α y]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact pd_exp hF.1 (Sum.inl α) (Sum.elim y z)
  refine ⟨fun y => (tame_slice hexp y).integrable, ?_, hpd_log⟩
  refine ⟨(hN_tame.contDiff 1).log fun y => (hN_pos y).ne', fun α => ?_⟩
  have heq : pd α (fun y => Real.log (∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ)) =
      fun y =>
        (∫ z, pd (Sum.inl α) F (Sum.elim y z) * Real.exp (F (Sum.elim y z)) ∂stdG κ) /
          ∫ z, Real.exp (F (Sum.elim y z)) ∂stdG κ := by
    ext y
    rw [hpd_log α y, div_eq_inv_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm _ _)
  rw [heq]
  exact reg_ratio hF hb (pd (Sum.inl α) F) (hF.2 (Sum.inl α))

end SpinGlass
