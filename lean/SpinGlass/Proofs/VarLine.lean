-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RecFlow
public import SpinGlass.Proofs.VarSecond
public import SpinGlass.Proofs.VarLower
public import SpinGlass.Proofs.ChainDense

/-! The objective along lines of covariances and fields. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Set
namespace SpinGlass
variable {k L : ℕ}

/-- The covariances on the segment. -/
def segQ (Q₀ Q₁ : ℕ → Mat k) (t : ℝ) (m : ℕ) : Mat k := (1 - t) • Q₀ m + t • Q₁ m

/-- The direction of the path after the increment `i`. -/
def dirAt (Q₀ Q₁ : ℕ → Mat k) (i : ℕ) : Mat k := cum Q₁ (i + 1) - cum Q₀ (i + 1)

/-- `∑ δ_i u_i`, the time integral of a step function. -/
def timeSum (a : ℕ → ℝ) (L : ℕ) (u : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range L, (a (i + 1) - a i) * u i

private def theta (t : ℝ) : ℝ := Real.arcsin (Real.sqrt t)

private lemma sin_theta {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.sin (theta t) = Real.sqrt t :=
  Real.sin_arcsin (by linarith [Real.sqrt_nonneg t]) (by simpa using Real.sqrt_le_sqrt ht.2.le)

private lemma sin_sq_theta {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.sin (theta t) ^ 2 = t := by
  rw [sin_theta ht, Real.sq_sqrt ht.1.le]

private lemma cos_theta {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.cos (theta t) = Real.sqrt (1 - t) := by
  rw [theta, Real.cos_arcsin, Real.sq_sqrt ht.1.le]

private lemma segQ_sin_sq (Q₀ Q₁ : ℕ → Mat k) (θ : ℝ) :
    segQ Q₀ Q₁ (Real.sin θ ^ 2) = rotQ Q₀ Q₁ θ := by
  have h : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  ext m i j
  simp [segQ, rotQ, h]

private lemma rotQ_theta (Q₀ Q₁ : ℕ → Mat k) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    rotQ Q₀ Q₁ (theta t) = segQ Q₀ Q₁ t := by
  rw [← segQ_sin_sq, sin_sq_theta ht]

private lemma rotQ_self (Q₀ : ℕ → Mat k) (θ : ℝ) : rotQ Q₀ Q₀ θ = Q₀ := by
  ext m i j
  simp only [rotQ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc Real.cos θ ^ 2 * Q₀ m i j + Real.sin θ ^ 2 * Q₀ m i j
      = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * Q₀ m i j := by ring
    _ = Q₀ m i j := by rw [Real.sin_sq_add_cos_sq, one_mul]

private lemma segQ_self (Q₀ : ℕ → Mat k) (u : ℝ) : segQ Q₀ Q₀ u = Q₀ := by
  ext m i j
  simp only [segQ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma hasDerivAt_sin_sq (θ : ℝ) :
    HasDerivAt (fun x => Real.sin x ^ 2) (2 * (Real.sin θ * Real.cos θ)) θ := by
  have h := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
  simp_rw [← sq] at h
  convert h using 1
  ring

open Filter Topology in
private lemma hasDerivAt_of_sin_sq {g G : ℝ → ℝ} {t c : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hEq : ∀ u ∈ Ioo (0 : ℝ) 1, g u = G (theta u))
    (hG : HasDerivAt G (2 * (Real.sin (theta t) * Real.cos (theta t)) * c) (theta t)) :
    HasDerivAt g c t := by
  have hd_ne : 2 * (Real.sin (theta t) * Real.cos (theta t)) ≠ 0 := by
    rw [sin_theta ht, cos_theta ht]
    exact mul_ne_zero two_ne_zero (mul_ne_zero
      (Real.sqrt_pos.mpr ht.1).ne' (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne')
  have hθ_cont : ContinuousAt theta t :=
    Real.continuous_arcsin.continuousAt.comp Real.continuous_sqrt.continuousAt
  have hθ_tendsto : Tendsto theta (𝓝[≠] t) (𝓝[≠] theta t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hθ_cont.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2),
      self_mem_nhdsWithin] with u hu hne
    have hne' : u ≠ t := hne
    intro hEqθ
    have hEqθ' : theta u = theta t := hEqθ
    exact hne' (by rw [← sin_sq_theta hu, ← sin_sq_theta ht, hEqθ'])
  have h1 : Tendsto (fun u => slope G (theta t) (theta u)) (𝓝[≠] t)
      (𝓝 (2 * (Real.sin (theta t) * Real.cos (theta t)) * c)) :=
    (hasDerivAt_iff_tendsto_slope.mp hG).comp hθ_tendsto
  have h2 : Tendsto (fun u => slope (fun θ => Real.sin θ ^ 2) (theta t) (theta u)) (𝓝[≠] t)
      (𝓝 (2 * (Real.sin (theta t) * Real.cos (theta t)))) :=
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sin_sq (theta t))).comp hθ_tendsto
  have hdiv := h1.div h2 hd_ne
  rw [mul_div_cancel_left₀ c hd_ne] at hdiv
  rw [hasDerivAt_iff_tendsto_slope]
  refine hdiv.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2),
    self_mem_nhdsWithin] with u hu hne
  have hne' : u ≠ t := hne
  have hneθ : theta u ≠ theta t := fun h =>
    hne' (by rw [← sin_sq_theta hu, ← sin_sq_theta ht, h])
  simp only [Pi.div_apply, slope_def_field, hEq u hu, hEq t ht]
  have hu_eq : u - t = Real.sin (theta u) ^ 2 - Real.sin (theta t) ^ 2 := by
    rw [sin_sq_theta hu, sin_sq_theta ht]
  have hsub_ne : theta u - theta t ≠ 0 := sub_ne_zero.mpr hneθ
  have hsin_ne : Real.sin (theta u) ^ 2 - Real.sin (theta t) ^ 2 ≠ 0 := by
    rw [← hu_eq]; exact sub_ne_zero.mpr hne'
  rw [hu_eq, div_eq_div_iff (div_ne_zero hsin_ne hsub_ne) hsin_ne]
  simp only [div_eq_mul_inv]
  ring

private lemma field_add_smul (ν : FiniteLaw k) (h η : Vec k → ℝ) (t : ℝ) :
    ν.field (fun s => h s + t * η s) = ν.field h + t * ν.field η := by
  simp only [FiniteLaw.field, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

private lemma sum_coe_eq {α : Type*} (S : Finset α) (f : α → ℝ) :
    ∑ s : S, f s = ∑ s ∈ S, f s := by
  simp [Finset.sum_attach]

private lemma sum_weight_eq_field (ν : FiniteLaw k) (η : Vec k → ℝ) :
    ∑ s : ν.supp, ν.weight s * η s = ν.field η :=
  sum_coe_eq ν.supp (fun s => ν.weight s * η s)

private lemma sum_weight_mul_spin_eq_second (ν : FiniteLaw k) (p q : Fin k) :
    ∑ s : ν.supp, ν.weight s * ((s : Vec k) p * (s : Vec k) q) = ν.second p q := by
  rw [sum_coe_eq ν.supp (fun s => ν.weight s * (s p * s q))]
  simp [FiniteLaw.second, Matrix.sum_apply, outer]

private lemma dotM_comm (A B : Mat k) : dotM A B = dotM B A := by
  simp only [dotM, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  first
  | exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  | (rw [Finset.sum_comm]
     exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private lemma dotM_smul_left (c : ℝ) (A B : Mat k) : dotM (c • A) B = c * dotM A B := by
  simp only [dotM, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma dotM_smul_right (c : ℝ) (A B : Mat k) : dotM A (c • B) = c * dotM A B := by
  rw [dotM_comm, dotM_smul_left, dotM_comm]

private lemma dotM_zero_left (B : Mat k) : dotM 0 B = 0 := by
  simp [dotM]

private lemma dotM_self_nonneg {M : Mat k} (hM : M.transpose = M) : 0 ≤ dotM M M := by
  have hsymm : ∀ p q, M q p = M p q := fun p q => congr_fun (congr_fun hM p) q
  simp only [dotM, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_
  first
  | exact mul_self_nonneg _
  | (rw [hsymm p q]; exact mul_self_nonneg _)

private lemma transpose_eq_of_posSemidef {Q : Mat k} (hQ : Q.PosSemidef) : Q.transpose = Q := by
  rw [← root_mul_transpose hQ, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma transpose_dirAt {Q₀ Q₁ : ℕ → Mat k}
    (h₀ : ∀ m, (Q₀ m).PosDef) (h₁ : ∀ m, (Q₁ m).PosDef) (i : ℕ) :
    (dirAt Q₀ Q₁ i).transpose = dirAt Q₀ Q₁ i := by
  ext p q
  simp only [Matrix.transpose_apply, dirAt, cum, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.sum_apply, Finset.sum_apply]
  have hs₀ : ∀ l, Q₀ l q p = Q₀ l p q := fun l =>
    congr_fun (congr_fun (transpose_eq_of_posSemidef (h₀ l).posSemidef) p) q
  have hs₁ : ∀ l, Q₁ l q p = Q₁ l p q := fun l =>
    congr_fun (congr_fun (transpose_eq_of_posSemidef (h₁ l).posSemidef) p) q
  simp [hs₀, hs₁]

private lemma transpose_conj {Z M : Mat k} (hZ : Z.transpose = Z) (hM : M.transpose = M) :
    (Z * M * Z).transpose = Z * M * Z := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hZ, hM, Matrix.mul_assoc]

private lemma V_eq {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (Y : Flow ι σ) (θ : ℝ) :
    Y.V θ = fun s y => Y.η s + (Y.dir θ).U s y := by
  ext s y; simp [Flow.V, add_comm]

private lemma siteTower_eq (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times L a)
    {Q Q' : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef) (hQ' : ∀ m, (Q' m).PosSemidef)
    {h h' : Vec k → ℝ} (hQQ : Q = Q') (hhh : h = h') :
    siteTower ν ha hQ h = siteTower ν ha hQ' h' := by
  subst hQQ; subst hhh; rfl

private lemma tower_dir_eq {ν : FiniteLaw k} {W W' : Tower ν L} (hW : W = W')
    {A : W.chain.Direction} {A' : W'.chain.Direction} (hA : A.A = A'.A)
    (η₀ : ν.supp → ℝ) :
    W.chain.dual (fun s y => η₀ s + A.U s y) = W'.chain.dual (fun s y => η₀ s + A'.U s y) ∧
    A.T = A'.T ∧ W.chain.K = W'.chain.K := by
  subst hW
  have hAA : A = A' := by
    cases A; cases A'; simp only at hA; subst hA; rfl
  subst hAA
  exact ⟨rfl, rfl, rfl⟩

private lemma E_spin {ν : FiniteLaw k} {W : Tower ν L} (hν : W.SpinLaw) (φ : ν.supp → ℝ) :
    W.chain.E (fun s _ => φ s) = ∑ s : ν.supp, ν.weight s * φ s := by
  unfold Chain.E
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : ∫ y, Real.exp (W.chain.J s y) ∂stdG (Fin L × Fin k) = ν.weight s := by
    have h1 := hν s
    unfold Chain.E at h1
    rw [Finset.sum_eq_single s] at h1
    · simpa using h1
    · intro t _ hts; simp [hts]
    · simp
  rw [integral_mul_const, hs]

private lemma sum_fin_le_eq_range {i : ℕ} (hi : i < L) (f : ℕ → ℝ) :
    (∑ l : Fin L, if (l : ℕ) ≤ i then f l else 0) = ∑ l ∈ Finset.range (i + 1), f l := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ i then f l else 0) L]
  rw [← Finset.sum_filter]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private lemma aplus_siteFlow (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times L a)
    {Q₀ Q₁ : ℕ → Mat k} (h₀ : ∀ m, (Q₀ m).PosDef) (h₁ : ∀ m, (Q₁ m).PosDef)
    (h η : Vec k → ℝ) (θ : ℝ) {i : ℕ} (hi : i < L) :
    (rotTower ν ha h₀ h₁ h η θ).aplus ((siteFlow ν ha h₀ h₁ h η).dir θ) i =
      (2 : ℝ) • dirAt Q₀ Q₁ i := by
  ext p q
  simp only [Tower.aplus, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, dirAt, cum,
    Matrix.sub_apply, Matrix.sum_apply, Finset.sum_apply]
  have hpush : ∀ l : Fin L, (Q₁ l - Q₀ l) p q =
      ∑ β : Fin L × Fin k, ∑ β' : Fin L × Fin k,
        blk (fun m => root (rotQ Q₀ Q₁ θ m)) β (l, p) * rotA Q₀ Q₁ θ β β' *
          blk (fun m => root (rotQ Q₀ Q₁ θ m)) β' (l, q) := by
    intro l
    have h1 := rotA_push h₀ h₁ θ (l, p) (l, q)
    simpa using h1.symm
  have hsum : ∑ l ∈ Finset.range (i + 1), (Q₁ l p q - Q₀ l p q) =
      ∑ l : Fin L, if (l : ℕ) ≤ i then (Q₁ l - Q₀ l) p q else 0 := by
    rw [sum_fin_le_eq_range hi (fun l => (Q₁ l - Q₀ l) p q)]
    simp [Matrix.sub_apply]
  have h2 : 2 * ((1 / 2 : ℝ) * ∑ l ∈ Finset.range (i + 1), Q₁ l p q -
      (1 / 2 : ℝ) * ∑ l ∈ Finset.range (i + 1), Q₀ l p q) =
      ∑ l ∈ Finset.range (i + 1), (Q₁ l p q - Q₀ l p q) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [h2, hsum]
  symm
  calc ∑ l : Fin L, (if (l : ℕ) ≤ i then (Q₁ l - Q₀ l) p q else 0)
      = ∑ l : Fin L, ∑ β : Fin L × Fin k, ∑ β' : Fin L × Fin k,
          if (l : ℕ) ≤ i then
            blk (fun m => root (rotQ Q₀ Q₁ θ m)) β (l, p) * rotA Q₀ Q₁ θ β β' *
              blk (fun m => root (rotQ Q₀ Q₁ θ m)) β' (l, q)
          else 0 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs
        · exact hpush l
        · simp
    _ = ∑ β : Fin L × Fin k, ∑ β' : Fin L × Fin k, ∑ l : Fin L,
          if (l : ℕ) ≤ i then
            blk (fun m => root (rotQ Q₀ Q₁ θ m)) β (l, p) * rotA Q₀ Q₁ θ β β' *
              blk (fun m => root (rotQ Q₀ Q₁ θ m)) β' (l, q)
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
        by_cases hbb : β.1 = β'.1
        · rw [Finset.sum_eq_single β.1]
          · simp [blk, rotTower, siteTower, siteFlow, ← hbb]
          · intro l _ hl
            simp [blk, Ne.symm hl]
          · simp
        · have hA0 : rotA Q₀ Q₁ θ β β' = 0 := by simp [rotA, hbb]
          simp [siteFlow, hA0]

private lemma aplus_siteFlow_last (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times L a)
    {Q₀ Q₁ : ℕ → Mat k} (h₀ : ∀ m, (Q₀ m).PosDef) (h₁ : ∀ m, (Q₁ m).PosDef)
    (h η : Vec k → ℝ) (θ : ℝ) :
    (rotTower ν ha h₀ h₁ h η θ).aplus ((siteFlow ν ha h₀ h₁ h η).dir θ) (L - 1) =
      (2 : ℝ) • (cum Q₁ L - cum Q₀ L) := by
  cases L with
  | zero =>
    ext p q
    simp [Tower.aplus, cum, Fintype.sum_prod_type]
  | succ L' =>
    simpa [dirAt] using aplus_siteFlow ν ha h₀ h₁ h η θ (Nat.lt_succ_self L')

private lemma obj_rot (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times L a)
    {Q₀ Q₁ : ℕ → Mat k} (h₀ : ∀ m, (Q₀ m).PosDef) (h₁ : ∀ m, (Q₁ m).PosDef)
    (h η : Vec k → ℝ) (θ : ℝ) :
    ν.obj a (segQ Q₀ Q₁ (Real.sin θ ^ 2)) L (fun s => h s + Real.sin θ ^ 2 * η s) =
      (siteFlow ν ha h₀ h₁ h η).φ θ - ν.field h - Real.sin θ ^ 2 * ν.field η := by
  rw [FiniteLaw.obj, segQ_sin_sq]
  have hval := siteFlow_value ν ha h₀ h₁ h η θ
  change climb a (rotQ Q₀ Q₁ θ) (ν.terminal (rotH h η θ)) L 0 0 -
    ν.field (fun s => h s + Real.sin θ ^ 2 * η s) = _
  rw [← hval, field_add_smul]
  ring

private lemma line_derivs (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times L a)
    {Q₀ Q₁ : ℕ → Mat k} (h₀ : ∀ m, (Q₀ m).PosDef) (h₁ : ∀ m, (Q₁ m).PosDef)
    (h η : Vec k → ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u => ν.obj a (segQ Q₀ Q₁ u) L (fun s => h s + u * η s))
      (((siteFlow ν ha h₀ h₁ h η).X (theta t)).E ((siteFlow ν ha h₀ h₁ h η).V (theta t)) -
        ν.field η) t ∧
    HasDerivAt (fun u => ((siteFlow ν ha h₀ h₁ h η).X (theta u)).E
        ((siteFlow ν ha h₀ h₁ h η).V (theta u)) - ν.field η)
      (((siteFlow ν ha h₀ h₁ h η).X (theta t)).dual ((siteFlow ν ha h₀ h₁ h η).V (theta t)) -
        ((siteFlow ν ha h₀ h₁ h η).dir (theta t)).T / 2) t := by
  set Y := siteFlow ν ha h₀ h₁ h η
  constructor
  · refine hasDerivAt_of_sin_sq ht
      (G := fun θ => Y.φ θ - ν.field h - Real.sin θ ^ 2 * ν.field η) ?_ ?_
    · intro u hu
      have h1 := obj_rot ν ha h₀ h₁ h η (theta u)
      rw [sin_sq_theta hu] at h1 ⊢
      exact h1
    · have hG := ((Y.deriv_one (theta t)).sub_const (ν.field h)).sub
        ((hasDerivAt_sin_sq (theta t)).mul_const (ν.field η))
      convert hG using 1
      ring
  · refine hasDerivAt_of_sin_sq ht
      (G := fun θ => (Y.X θ).E (Y.V θ) - ν.field η) (fun _ _ => rfl) ?_
    exact (Y.deriv_two (theta t)).sub_const (ν.field η)

private lemma U_self_eq_zero (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times L a)
    {Q₀ : ℕ → Mat k} (h₀ : ∀ m, (Q₀ m).PosDef) (h η : Vec k → ℝ)
    (θ : ℝ) (s : ν.supp) (y : Fin L × Fin k → ℝ) :
    ((siteFlow ν ha h₀ h₀ h η).dir θ).U s y = 0 := by
  set Y := siteFlow ν ha h₀ h₀ h η
  have hA : ∀ β β', (Y.dir θ).A β β' = 0 := fun β β' => by
    simp [Y, siteFlow, rotA]
  have hdot : ∀ u : (Option (Fin L × Fin k) → ℝ) → ℝ, ContDiff ℝ 1 u →
      Y.dot u u (Y.at' θ y) = 0 := fun u hu => by
    rw [Y.dot_at hu hu]
    simp [hA]
  rw [Y.U_at, hdot (Y.J s) (Y.J_mild s).1]
  have hsum : ∑ i ∈ Finset.range Y.L, Y.c i * Y.dot (Y.G i) (Y.G i) (Y.at' θ y) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hdot (Y.G i) (rotG_mild ν ha h₀ h₀ h η (Finset.mem_range.mp hi)).1, mul_zero]
  rw [hsum]
  norm_num

variable (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times L a) {Q₀ Q₁ : ℕ → Mat k}
  (h₀ : ∀ m, (Q₀ m).PosDef) (h₁ : ∀ m, (Q₁ m).PosDef)

/-- The law of the spin is `ν` at a minimizer, for any tower with the levels of the recursion. -/
theorem spinLaw_of_isMin {h : Vec k → ℝ} (hh : ν.IsMin a Q₀ L h) :
    (siteTower ν ha (fun m => (h₀ m).posSemidef) h).SpinLaw := by
  classical
  intro s
  let η : Vec k → ℝ := fun x => if x = (s : Vec k) then 1 else 0
  let h' : Vec k → ℝ := fun x => h x - (1 / 2 : ℝ) * η x
  let Y := siteFlow ν ha h₀ h₀ h' η
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hd := (line_derivs ν ha h₀ h₀ h' η hhalf).1
  have hmin : IsLocalMin
      (fun u => ν.obj a (segQ Q₀ Q₀ u) L (fun x => h' x + u * η x)) (1 / 2) := by
    refine Filter.Eventually.of_forall fun u => ?_
    have h1 : (fun x => h' x + (1 / 2 : ℝ) * η x) = h := by
      ext x; dsimp [h']; ring
    dsimp only
    rw [segQ_self, segQ_self, h1]
    exact hh _
  have hzero : (Y.X (theta (1 / 2))).E (Y.V (theta (1 / 2))) - ν.field η = 0 :=
    hmin.hasDerivAt_eq_zero hd
  have hW : rotTower ν ha h₀ h₀ h' η (theta (1 / 2)) =
      siteTower ν ha (fun m => (h₀ m).posSemidef) h := by
    refine siteTower_eq ν ha _ _ (rotQ_self Q₀ (theta (1 / 2))) ?_
    ext x
    simp only [rotH, sin_sq_theta hhalf, h']
    ring
  have hV : Y.V (theta (1 / 2)) = fun t _ => if t = s then 1 else 0 := by
    rw [V_eq]
    ext t y
    rw [U_self_eq_zero ν ha h₀ h' η (theta (1 / 2)) t y, add_zero]
    change η (t : Vec k) = _
    by_cases hts : t = s
    · subst hts; simp [η]
    · have hne : (t : Vec k) ≠ (s : Vec k) := fun e => hts (Subtype.ext e)
      simp [η, hts, hne]
  have hfield : ν.field η = ν.weight s := by
    rw [← sum_weight_eq_field, Finset.sum_eq_single s]
    · simp [η]
    · intro t _ hts
      have hne : (t : Vec k) ≠ (s : Vec k) := fun e => hts (Subtype.ext e)
      simp [η, hne]
    · simp
  have hE : (siteTower ν ha (fun m => (h₀ m).posSemidef) h).chain.E
      (fun t _ => if t = s then 1 else 0) = (Y.X (theta (1 / 2))).E (Y.V (theta (1 / 2))) := by
    change _ = (rotTower ν ha h₀ h₀ h' η (theta (1 / 2))).chain.E (Y.V (theta (1 / 2)))
    rw [hV, hW]
  linarith

include ha h₀ h₁ in
theorem line_second (h η : Vec k → ℝ) : ∃ φ₁ φ₂ : ℝ → ℝ, ∀ t ∈ Ioo (0 : ℝ) 1,
    HasDerivAt (fun t => ν.obj a (segQ Q₀ Q₁ t) L (fun s => h s + t * η s)) (φ₁ t) t ∧
    HasDerivAt φ₁ (φ₂ t) t ∧
    -(2 * (ν.radius ^ 4 * timeSum a L fun i => dotM (dirAt Q₀ Q₁ i) (dirAt Q₀ Q₁ i))) ≤ φ₂ t := by
  let Y := siteFlow ν ha h₀ h₁ h η
  let φ₁ : ℝ → ℝ := fun u => (Y.X (theta u)).E (Y.V (theta u)) - ν.field η
  let φ₂ : ℝ → ℝ := fun u => (Y.X (theta u)).dual (Y.V (theta u)) - (Y.dir (theta u)).T / 2
  refine ⟨φ₁, φ₂, fun t ht => ?_⟩
  have ⟨h1, h2⟩ := line_derivs ν ha h₀ h₁ h η ht
  refine ⟨h1, h2, ?_⟩
  have hdual : 0 ≤ (Y.X (theta t)).dual (Y.V (theta t)) := by
    refine (Y.X (theta t)).dual_nonneg ?_
    rw [V_eq]
    intro s
    exact (reg_const (Y.η s)).add ((Y.X (theta t)).U_tame (Y.dir (theta t)) s)
  have hT_le : (Y.dir (theta t)).T ≤
      4 * (ν.radius ^ 4 * timeSum a L fun i => dotM (dirAt Q₀ Q₁ i) (dirAt Q₀ Q₁ i)) := by
    have hle := (rotTower ν ha h₀ h₁ h η (theta t)).T_le (Y.dir (theta t))
    have hsum : ∑ i ∈ Finset.range L,
        ((rotTower ν ha h₀ h₁ h η (theta t)).a (i + 1) -
          (rotTower ν ha h₀ h₁ h η (theta t)).a i) *
        dotM ((rotTower ν ha h₀ h₁ h η (theta t)).aplus (Y.dir (theta t)) i)
          ((rotTower ν ha h₀ h₁ h η (theta t)).aplus (Y.dir (theta t)) i) =
        4 * timeSum a L fun i => dotM (dirAt Q₀ Q₁ i) (dirAt Q₀ Q₁ i) := by
      rw [timeSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [aplus_siteFlow ν ha h₀ h₁ h η (theta t) (Finset.mem_range.mp hi),
        dotM_smul_left, dotM_smul_right]
      change (a (i + 1) - a i) * _ = _
      ring
    rw [hsum] at hle
    exact hle.trans_eq (by ring)
  dsimp only [φ₂]
  linarith

include ha h₀ h₁ in
theorem line_first {h : Vec k → ℝ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hh : ν.IsMin a (segQ Q₀ Q₁ t) L h) :
    HasDerivAt (fun t => ν.obj a (segQ Q₀ Q₁ t) L h)
      (dotM (cum Q₁ L - cum Q₀ L) ν.second -
        timeSum a L fun i => dotM (ν.mom a (segQ Q₀ Q₁ t) L h (i + 1)) (dirAt Q₀ Q₁ i)) t := by
  set Y := siteFlow ν ha h₀ h₁ h 0
  set W := rotTower ν ha h₀ h₁ h 0 (theta t)
  let A : W.chain.Direction := Y.dir (theta t)
  have hd := (line_derivs ν ha h₀ h₁ h 0 ht).1
  have hfun : (fun u => ν.obj a (segQ Q₀ Q₁ u) L (fun s => h s + u * (0 : Vec k → ℝ) s)) =
      (fun u => ν.obj a (segQ Q₀ Q₁ u) L h) := by
    funext u; congr 1; funext s; simp
  rw [hfun] at hd
  convert hd using 1
  have hfield0 : ν.field 0 = 0 := by simp [FiniteLaw.field]
  have hV : Y.V (theta t) = A.U := by
    rw [V_eq]
    ext s y
    change (0 : Vec k → ℝ) s + A.U s y = A.U s y
    simp
  change _ = W.chain.E (Y.V (theta t)) - ν.field 0
  rw [hfield0, sub_zero, hV]
  have hQ_t : ∀ m, (segQ Q₀ Q₁ t m).PosDef := fun m => by
    rw [← rotQ_theta Q₀ Q₁ ht]
    exact rotQ_posDef h₀ h₁ (theta t) m
  have hW : W = siteTower ν ha (fun m => (hQ_t m).posSemidef) h := by
    refine siteTower_eq ν ha _ _ (rotQ_theta Q₀ Q₁ ht) ?_
    ext s; simp [rotH]
  have hSpin : W.SpinLaw := by
    rw [hW]
    exact spinLaw_of_isMin ν ha hQ_t hh
  rw [W.U_mean A]
  have hfirst : W.aplus A (L - 1) = (2 : ℝ) • (cum Q₁ L - cum Q₀ L) :=
    aplus_siteFlow_last ν ha h₀ h₁ h 0 (theta t)
  have hsec : (Matrix.of fun p q => W.chain.E fun s _ => (s : Vec k) p * (s : Vec k) q) =
      ν.second := by
    ext p q
    simp only [Matrix.of_apply]
    rw [E_spin hSpin, sum_weight_mul_spin_eq_second]
  have hsum : ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) *
      dotM (W.aplus A i)
        (Matrix.of fun p q => W.pull
          (fun x => pd p (W.F (i + 1)) x * pd q (W.F (i + 1)) x) (i + 1) 0 0) =
      2 * timeSum a L fun i => dotM (ν.mom a (segQ Q₀ Q₁ t) L h (i + 1)) (dirAt Q₀ Q₁ i) := by
    rw [timeSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiL : i < L := Finset.mem_range.mp hi
    have hap : W.aplus A i = (2 : ℝ) • dirAt Q₀ Q₁ i :=
      aplus_siteFlow ν ha h₀ h₁ h 0 (theta t) hiL
    have hmom : (Matrix.of fun p q => W.pull
        (fun x => pd p (W.F (i + 1)) x * pd q (W.F (i + 1)) x) (i + 1) 0 0) =
        ν.mom a (segQ Q₀ Q₁ t) L h (i + 1) := by
      ext p q
      simp only [Matrix.of_apply]
      rw [hW]
      exact (mom_eq_pull ν ha (fun m => (hQ_t m).posSemidef) h hiL p q).symm
    rw [hap, hmom, dotM_smul_left, dotM_comm (dirAt Q₀ Q₁ i)]
    change (a (i + 1) - a i) * _ = _
    ring
  rw [hfirst, hsec, hsum, dotM_smul_left]
  ring

include ha h₀ h₁ in
theorem line_key {h : Vec k → ℝ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hh : ν.IsMin a (segQ Q₀ Q₁ t) L h) {Z : Mat k} (hZ : Z.PosSemidef) (hZZ : Z * Z = ν.cov)
    {B : ℝ} (hB : ∑ l ∈ Finset.range L, (segQ Q₀ Q₁ t l).trace ≤ B) :
    ∃ (η : Vec k → ℝ) (φ₁ : ℝ → ℝ) (φ₂ : ℝ),
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt
        (fun u => ν.obj a (segQ Q₀ Q₁ u) L (fun s => h s + (u - t) * η s)) (φ₁ u) u) ∧
      HasDerivAt φ₁ φ₂ t ∧
      φ₂ ≤ -(2 * (Real.exp (-(16 * ν.radius ^ 2 * B) - 4 * ν.radius * Real.sqrt B) /
        (1 + 2 * ν.radius ^ 2 * B) * timeSum a L fun i =>
          dotM (Z * dirAt Q₀ Q₁ i * Z) (Z * dirAt Q₀ Q₁ i * Z))) := by
  classical
  let Y₀ := siteFlow ν ha h₀ h₁ h 0
  let W₀ := rotTower ν ha h₀ h₁ h 0 (theta t)
  let A₀ : W₀.chain.Direction := Y₀.dir (theta t)
  obtain ⟨η₀, hη₀⟩ := W₀.chain.key_dual A₀
  let η : Vec k → ℝ := fun x => if hx : x ∈ ν.supp then η₀ ⟨x, hx⟩ else 0
  let h' : Vec k → ℝ := fun x => h x - t * η x
  let Y := siteFlow ν ha h₀ h₁ h' η
  let W := rotTower ν ha h₀ h₁ h' η (theta t)
  let A : W.chain.Direction := Y.dir (theta t)
  let φ₁ : ℝ → ℝ := fun u => (Y.X (theta u)).E (Y.V (theta u)) - ν.field η
  let φ₂ : ℝ := W.chain.dual (Y.V (theta t)) - A.T / 2
  refine ⟨η, φ₁, φ₂, ?_, (line_derivs ν ha h₀ h₁ h' η ht).2, ?_⟩
  · intro u hu
    have hfun : (fun v => ν.obj a (segQ Q₀ Q₁ v) L (fun s => h' s + v * η s)) =
        (fun v => ν.obj a (segQ Q₀ Q₁ v) L (fun s => h s + (v - t) * η s)) := by
      funext v; congr 1; funext s; dsimp [h']; ring
    have hd := (line_derivs ν ha h₀ h₁ h' η hu).1
    rwa [hfun] at hd
  · have hQ_t : ∀ m, (segQ Q₀ Q₁ t m).PosDef := fun m => by
      rw [← rotQ_theta Q₀ Q₁ ht]
      exact rotQ_posDef h₀ h₁ (theta t) m
    have hW : W = siteTower ν ha (fun m => (hQ_t m).posSemidef) h := by
      refine siteTower_eq ν ha _ _ (rotQ_theta Q₀ Q₁ ht) ?_
      ext s; simp only [rotH, sin_sq_theta ht, h']; ring
    have hW₀ : W₀ = siteTower ν ha (fun m => (hQ_t m).posSemidef) h := by
      refine siteTower_eq ν ha _ _ (rotQ_theta Q₀ Q₁ ht) ?_
      ext s; simp [rotH]
    have hWW₀ : W = W₀ := hW.trans hW₀.symm
    have hV : Y.V (theta t) = fun s y => η₀ s + A.U s y := by
      rw [V_eq]
      ext s y
      change η (s : Vec k) + A.U s y = η₀ s + A.U s y
      simp [η, s.2]
    have ⟨hdual_eq, hT_eq, hK_eq⟩ := tower_dir_eq hWW₀
      (A := A) (A' := A₀) rfl η₀
    have hdual_le : W.chain.dual (Y.V (theta t)) ≤
        W.chain.K / (1 + 2 * W.chain.K) * A.T := by
      rw [hV, hdual_eq, hT_eq, hK_eq]
      exact hη₀
    set tot := W.total
    set T := A.T
    have hK_val : W.chain.K = ν.radius ^ 2 * tot := rfl
    have htot_nonneg : 0 ≤ tot := W.total_nonneg
    have hK_nonneg : 0 ≤ W.chain.K := W.chain.K_nonneg
    have hdT_pos : 0 < 1 + 2 * (ν.radius ^ 2 * tot) := by
      rw [← hK_val]; linarith
    have hT_nonneg : 0 ≤ T := W.chain.T_nonneg A
    have hφ₂_T : φ₂ ≤ -(T / (2 * (1 + 2 * (ν.radius ^ 2 * tot)))) := by
      have h1 : φ₂ ≤ W.chain.K / (1 + 2 * W.chain.K) * T - T / 2 := by
        change W.chain.dual (Y.V (theta t)) - T / 2 ≤ _
        linarith
      have h2 : W.chain.K / (1 + 2 * W.chain.K) * T - T / 2 =
          -(T / (2 * (1 + 2 * (ν.radius ^ 2 * tot)))) := by
        rw [hK_val]
        have hne : 1 + 2 * (ν.radius ^ 2 * tot) ≠ 0 := hdT_pos.ne'
        field_simp
        ring
      linarith
    have hφ₂_nonpos : φ₂ ≤ 0 := by
      have h0 : 0 ≤ T / (2 * (1 + 2 * (ν.radius ^ 2 * tot))) :=
        div_nonneg hT_nonneg (by linarith)
      linarith
    set S := timeSum a L fun i =>
      dotM (Z * dirAt Q₀ Q₁ i * Z) (Z * dirAt Q₀ Q₁ i * Z)
    by_cases hLk : 0 < L ∧ 0 < k
    · rcases hLk with ⟨hL_pos, hk_pos⟩
      have hSpin : W.SpinLaw := by
        rw [hW]; exact spinLaw_of_isMin ν ha hQ_t hh
      have htot_eq : tot = ∑ l ∈ Finset.range L, (segQ Q₀ Q₁ t l).trace := by
        dsimp [tot]; rw [hW]; exact siteTower_total ν ha (fun m => (hQ_t m).posSemidef) h
      have htot_le_B : tot ≤ B := by rw [htot_eq]; exact hB
      have htot_pos : 0 < tot := by
        by_contra hle
        push_neg at hle
        have hzero : tot = 0 := le_antisymm hle htot_nonneg
        have hB0_zero : W.B 0 = 0 := by
          ext i j
          have hterm : ∑ i' : Fin k, ∑ j' : Fin k, W.B 0 i' j' ^ 2 = 0 := by
            have hsum0 : ∑ l ∈ Finset.range L, ∑ i' : Fin k, ∑ j' : Fin k, W.B l i' j' ^ 2 = 0 :=
              hzero
            have hnn : ∀ l ∈ Finset.range L, 0 ≤ ∑ i' : Fin k, ∑ j' : Fin k, W.B l i' j' ^ 2 :=
              fun l _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 0 (Finset.mem_range.mpr hL_pos)
          have hrow : ∑ j' : Fin k, W.B 0 i j' ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hterm i (Finset.mem_univ i)
          have hsq : W.B 0 i j ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hrow j (Finset.mem_univ j)
          exact sq_eq_zero_iff.mp hsq
        have hu : IsUnit (W.B 0) := by
          rw [hW]
          exact root_isUnit (hQ_t 0)
        rw [hB0_zero] at hu
        rcases isUnit_iff_exists_inv.mp hu with ⟨M, hM⟩
        rw [zero_mul] at hM
        have h10 : (1 : Mat k) ⟨0, hk_pos⟩ ⟨0, hk_pos⟩ = (0 : Mat k) ⟨0, hk_pos⟩ ⟨0, hk_pos⟩ :=
          congr_fun (congr_fun hM.symm ⟨0, hk_pos⟩) ⟨0, hk_pos⟩
        simp at h10
      have hR_nonneg : 0 ≤ ν.radius := by
        have hsum_pos : 0 < ∑ s : ν.supp, W.chain.E (fun t _ => if t = s then 1 else 0) := by
          have h1 : ∑ s : ν.supp, ∫ y, Real.exp (W.J s y) ∂stdG (Fin L × Fin k) = 1 := by
            simpa [Tower.pull] using W.E_pull (φ := fun _ => 1) (reg_const 1) (Nat.zero_le L)
          have h2 : ∀ s : ν.supp, W.chain.E (fun t _ => if t = s then 1 else 0) =
              ∫ y, Real.exp (W.J s y) ∂stdG (Fin L × Fin k) := fun s => by
            unfold Chain.E
            rw [Finset.sum_eq_single s]
            · simp [Tower.chain]
            · intro t _ hts; simp [hts]
            · simp
          simp_rw [h2, h1]
          norm_num
        obtain ⟨s, _, hs_pos⟩ : ∃ s ∈ (Finset.univ : Finset ν.supp),
            0 < W.chain.E (fun t _ => if t = s then 1 else 0) := by
          by_contra hall
          push_neg at hall
          linarith [Finset.sum_nonpos hall]
        have hms := W.mean_S_spin s (fun _ => (1 : ℝ))
        have hsq_pos : 0 < Real.sqrt (∑ _p : Fin k, (1 : ℝ) ^ 2) := by
          refine Real.sqrt_pos.mpr ?_
          simp [Nat.cast_pos.mpr hk_pos]
        have hc_pos : 0 < 2 * tot * Real.sqrt (∑ _p : Fin k, (1 : ℝ) ^ 2) *
            W.chain.E (fun t _ => if t = s then 1 else 0) := by
          positivity
        have hprod : 0 ≤ ν.radius * (2 * tot * Real.sqrt (∑ _p : Fin k, (1 : ℝ) ^ 2) *
            W.chain.E (fun t _ => if t = s then 1 else 0)) := by
          calc (0 : ℝ)
              ≤ |W.chain.E (fun t y => if t = s then ∑ p, (1 : ℝ) * W.S L y p else 0)| :=
                abs_nonneg _
            _ ≤ 2 * ν.radius * tot * Real.sqrt (∑ _p : Fin k, (1 : ℝ) ^ 2) *
                  W.chain.E (fun t _ => if t = s then 1 else 0) := hms
            _ = ν.radius * (2 * tot * Real.sqrt (∑ _p : Fin k, (1 : ℝ) ^ 2) *
                  W.chain.E (fun t _ => if t = s then 1 else 0)) := by ring
        nlinarith
      have hT_ge : 4 * Real.exp (-(16 * ν.radius ^ 2 * tot) - 4 * ν.radius * Real.sqrt tot) * S ≤ T := by
        have hge := W.T_ge hSpin A hZ hZZ
        have hsum_eq : ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) *
            dotM (Z * W.aplus A i * Z)
              (Z * W.aplus A i * Z) = 4 * S := by
          dsimp only [S, timeSum]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hiL : i < L := Finset.mem_range.mp hi
          have hap : W.aplus A i = (2 : ℝ) • dirAt Q₀ Q₁ i :=
            aplus_siteFlow ν ha h₀ h₁ h' η (theta t) hiL
          have hZsmul : Z * ((2 : ℝ) • dirAt Q₀ Q₁ i) * Z =
              (2 : ℝ) • (Z * dirAt Q₀ Q₁ i * Z) := by
            rw [mul_smul_comm, smul_mul_assoc]
          rw [hap, hZsmul, dotM_smul_left, dotM_smul_right]
          change (a (i + 1) - a i) * _ = _
          ring
        rw [hsum_eq] at hge
        calc 4 * Real.exp (-(16 * ν.radius ^ 2 * tot) - 4 * ν.radius * Real.sqrt tot) * S
            = Real.exp (-(16 * ν.radius ^ 2 * W.total) - 4 * ν.radius * Real.sqrt W.total) * (4 * S) := by
              dsimp only [tot]; ring
          _ ≤ T := hge
      have hS_nonneg : 0 ≤ S := by
        dsimp only [S, timeSum]
        refine Finset.sum_nonneg fun i hi => ?_
        refine mul_nonneg (sub_nonneg.mpr (ha.inc i (Finset.mem_range.mp hi)).le) ?_
        exact dotM_self_nonneg (transpose_conj (transpose_eq_of_posSemidef hZ)
          (transpose_dirAt h₀ h₁ i))
      set eB := Real.exp (-(16 * ν.radius ^ 2 * B) - 4 * ν.radius * Real.sqrt B)
      set eT := Real.exp (-(16 * ν.radius ^ 2 * tot) - 4 * ν.radius * Real.sqrt tot)
      set dB := 1 + 2 * ν.radius ^ 2 * B
      set dT := 1 + 2 * ν.radius ^ 2 * tot
      have hdT_pos' : 0 < dT := by dsimp [dT]; linarith
      have hdB_ge : dT ≤ dB := by
        dsimp [dT, dB]; nlinarith [sq_nonneg ν.radius]
      have hdB_pos : 0 < dB := hdT_pos'.trans_le hdB_ge
      have heT_pos : 0 < eT := Real.exp_pos _
      have heB_le : eB ≤ eT := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : Real.sqrt tot ≤ Real.sqrt B := Real.sqrt_le_sqrt htot_le_B
        nlinarith [sq_nonneg ν.radius]
      have hfrac : eB / dB ≤ eT / dT := by
        have hcross : eB * dT ≤ eT * dB := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right hcross
          (inv_nonneg.mpr (mul_pos hdB_pos hdT_pos').le)
        have hL : (eB * dT) * (dB * dT)⁻¹ = eB / dB := by
          have h1 : dB ≠ 0 := hdB_pos.ne'
          have h2 : dT ≠ 0 := hdT_pos'.ne'
          field_simp
        have hR : (eT * dB) * (dB * dT)⁻¹ = eT / dT := by
          have h1 : dB ≠ 0 := hdB_pos.ne'
          have h2 : dT ≠ 0 := hdT_pos'.ne'
          field_simp
        linarith
      have hstep1 : 2 * (eT / dT * S) ≤ T / (2 * dT) := by
        have hmul := mul_le_mul_of_nonneg_right hT_ge
          (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 2 * dT))
        have hL : (4 * eT * S) * (2 * dT)⁻¹ = 2 * (eT / dT * S) := by
          have h2 : dT ≠ 0 := hdT_pos'.ne'
          field_simp; ring
        have hR : T * (2 * dT)⁻¹ = T / (2 * dT) := by rw [div_eq_mul_inv]
        linarith
      have hstep2 : 2 * (eB / dB * S) ≤ 2 * (eT / dT * S) := by nlinarith
      have hφ₂_T' : φ₂ ≤ -(T / (2 * dT)) := by
        have hd_eq : 1 + 2 * (ν.radius ^ 2 * tot) = dT := by dsimp [dT]; ring
        rwa [hd_eq] at hφ₂_T
      linarith
    · have hS0 : S = 0 := by
        rcases not_and_or.mp hLk with hL0 | hk0
        · have hL : L = 0 := by omega
          simp [S, timeSum, hL]
        · have hk : k = 0 := by omega
          have hmat0 : ∀ i, Z * dirAt Q₀ Q₁ i * Z = 0 := fun i => by
            ext p q; have := p.isLt; omega
          simp [S, timeSum, hmat0, dotM_zero_left]
      rw [hS0, mul_zero, mul_zero, neg_zero]
      exact hφ₂_nonpos

end SpinGlass
