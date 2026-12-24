-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffDefs
public import SpinGlass.Proofs.LimOrder

/-! The recursion which starts with `log ∑ exp x_i` as a recursion for the law of the basis
vectors, its derivative along a segment of covariances, and the order of the moments. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Set
namespace SpinGlass.Aff
variable {k L : ℕ}

/-- The uniform law of the basis vectors. -/
def unitLaw (k : ℕ) [NeZero k] : FiniteLaw k where
  supp := Finset.univ.image fun i : Fin k => EuclideanSpace.single i (1 : ℝ)
  weight := fun _ => 1 / k
  pos := fun _ _ => by
    have : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    positivity
  total := by
    rw [Finset.sum_image]
    · have : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
      simp [this]
    · intro i _ j _ h
      by_contra hij
      have := congrFun (congrArg WithLp.ofLp h) i
      simp [hij] at this

/-- The field of the compensator: half of the diagonal of `D`, with a minus sign. -/
def diagField (D : Mat k) (s : Vec k) : ℝ := -(∑ p, D p p * s p) / 2

/-! ### Tools of the recursion -/
open Filter Topology

section
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)

private theorem E_fsum {τ : Type} (s : Finset τ) {F : τ → Chain.Fn ι σ}
    (hF : ∀ t ∈ s, Chain.TameS (F t)) :
    X.E (fun u y => ∑ t ∈ s, F t u y) = ∑ t ∈ s, X.E (F t) := by
  have h1 : ∀ u : σ, ∫ y, Real.exp (X.J u y) * ∑ t ∈ s, F t u y ∂stdG ι =
      ∑ t ∈ s, ∫ y, Real.exp (X.J u y) * F t u y ∂stdG ι := by
    intro u
    simp only [Finset.mul_sum]
    exact integral_finset_sum s fun t ht => X.integrable_E (hF t ht) u
  simp only [Chain.E, h1]
  exact Finset.sum_comm

private theorem E_smul (c : ℝ) (b : Chain.Fn ι σ) :
    X.E (fun s y => c * b s y) = c * X.E b := by
  simp only [Chain.E, Finset.mul_sum, ← integral_const_mul]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only []
  ring

private theorem E_add {b b' : Chain.Fn ι σ} (hb : Chain.TameS b) (hb' : Chain.TameS b') :
    X.E (fun s y => b s y + b' s y) = X.E b + X.E b' := by
  simp only [Chain.E, mul_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => integral_add (X.integrable_E hb s) (X.integrable_E hb' s)

private theorem E_const (c : ℝ) : X.E (fun _ _ => c) = c := by
  have h := E_smul X c (fun _ _ => 1)
  have h1 : X.E (fun _ _ => (1 : ℝ)) = 1 := by simpa [Chain.E] using X.total
  simpa [h1] using h

private theorem E_nonneg {b : Chain.Fn ι σ} (hb : ∀ s y, 0 ≤ b s y) : 0 ≤ X.E b :=
  Finset.sum_nonneg fun s _ => integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le (hb s y)

private theorem E_sq_le {b : Chain.Fn ι σ} (hb : Chain.TameS b) :
    X.E b ^ 2 ≤ X.E (fun s y => b s y ^ 2) := by
  have h2 : Chain.TameS (fun s y => b s y ^ 2) := fun s => by
    simpa only [sq] using Reg.mul (hb s) (hb s)
  have h3 : Chain.TameS (fun s y => (-(2 * X.E b)) * b s y) := fun s => Reg.const_mul (hb s) _
  have h4 : Chain.TameS (fun (_ : σ) (_ : ι → ℝ) => X.E b ^ 2) := fun _ => reg_const _
  have h5 : Chain.TameS (fun s y => b s y ^ 2 + (-(2 * X.E b)) * b s y) := fun s =>
    Reg.add (h2 s) (h3 s)
  have h0 : 0 ≤ X.E (fun s y => (b s y ^ 2 + (-(2 * X.E b)) * b s y) + X.E b ^ 2) :=
    E_nonneg X fun s y => by nlinarith [sq_nonneg (b s y - X.E b)]
  rw [E_add X h5 h4, E_add X h2 h3, E_smul, E_const] at h0
  nlinarith

/-- The quadratic form of a Gram matrix. -/
private theorem gram_form {k : ℕ} {M : Mat k} {u : Fin k → Chain.Fn ι σ}
    (hu : ∀ p, Chain.TameS (u p)) (hM : ∀ p q, M p q = X.E fun s y => u p s y * u q s y)
    (x : Fin k → ℝ) : star x ⬝ᵥ M.mulVec x = X.E fun s y => (∑ p, x p * u p s y) ^ 2 := by
  have e : (fun s y => (∑ p, x p * u p s y) ^ 2) =
      fun (s : σ) (y : ι → ℝ) => ∑ p, ∑ q, (x p * x q) * (u p s y * u q s y) := by
    funext s y
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have ht : ∀ p q, Chain.TameS (fun s y => (x p * x q) * (u p s y * u q s y)) := fun p q s =>
    Reg.const_mul (Reg.mul (hu p s) (hu q s)) _
  rw [e, E_fsum X _ fun p _ s => Reg.sum _ fun q _ => ht p q s]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [E_fsum X _ fun q _ => ht p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [E_smul, hM]
  ring

private theorem gram_herm {k : ℕ} {M : Mat k} {u : Fin k → Chain.Fn ι σ}
    (hM : ∀ p q, M p q = X.E fun s y => u p s y * u q s y) : M.IsHermitian := by
  ext p q
  rw [Matrix.conjTranspose_apply, star_trivial, hM, hM]
  simp only [mul_comm]

private theorem gram_psd {k : ℕ} {M : Mat k} {u : Fin k → Chain.Fn ι σ}
    (hu : ∀ p, Chain.TameS (u p)) (hM : ∀ p q, M p q = X.E fun s y => u p s y * u q s y) :
    M.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gram_herm X hM) fun x => by
    rw [gram_form X hu hM]
    exact E_nonneg X fun _ _ => sq_nonneg _

private theorem gram_le {k : ℕ} {M M' : Mat k} {u u' : Fin k → Chain.Fn ι σ}
    (hu : ∀ p, Chain.TameS (u p)) (hM : ∀ p q, M p q = X.E fun s y => u p s y * u q s y)
    (hu' : ∀ p, Chain.TameS (u' p)) (hM' : ∀ p q, M' p q = X.E fun s y => u' p s y * u' q s y)
    (h : ∀ x : Fin k → ℝ, X.E (fun s y => (∑ p, x p * u p s y) ^ 2) ≤
      X.E (fun s y => (∑ p, x p * u' p s y) ^ 2)) : (M' - M).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((gram_herm X hM').sub (gram_herm X hM))
    fun x => by
      rw [Matrix.sub_mulVec, dotProduct_sub, gram_form X hu hM, gram_form X hu' hM']
      exact sub_nonneg.mpr (h x)

private theorem cond_const_sum {k : ℕ} (i : ℕ) (c : Fin k → σ → ℝ) (x : Fin k → ℝ) (y : ι → ℝ) :
    X.cond i (fun s _ => ∑ p, x p * c p s) y = ∑ p, x p * X.cond i (fun s _ => c p s) y := by
  have pull : ∀ b : σ → ℝ, X.cond i (fun s _ => b s) y =
      ∑ s, (Real.exp (-X.g i y) * ∫ z, Real.exp (X.J s (X.splice i y z)) ∂stdG ι) * b s := by
    intro b
    simp only [Chain.cond, integral_mul_const]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [pull fun s => ∑ p, x p * c p s]
  simp only [fun p => pull (c p), Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => by ring

end


/-- At the root the gradient is the mean of the spin. -/
private theorem grad_root {k L : ℕ} {ν : FiniteLaw k} (W : Tower ν L) (p : Fin k) :
    pd p (W.F 0) 0 = W.chain.E (fun s _ => (s : Vec k) p) := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    have hF : W.F 0 = fun x => ν.terminal W.h (WithLp.toLp 2 x) := funext W.last
    have hS : ∀ y, W.S 0 y = 0 := fun y => by funext i; simp [Tower.S]
    have hJ : ∀ (s : ν.supp) y, W.J s y = W.h s - W.F 0 0 := fun s y => by
      simp [Tower.J, hS, W.times.top]
    have hZ : 0 < ∑ s ∈ ν.supp, Real.exp (W.h s + inner ℝ s (WithLp.toLp 2 (0 : Fin k → ℝ))) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) ν.nonempty
    have hE : W.chain.E (fun s _ => (s : Vec k) p) =
        ∑ s : ν.supp, Real.exp (W.h s - W.F 0 0) * (s : Vec k) p := by
      change ∑ s : ν.supp, ∫ y, Real.exp (W.J s y) * (s : Vec k) p ∂stdG (Fin 0 × Fin k) = _
      simp only [hJ, integral_const, probReal_univ, one_smul]
    rw [hE, hF, terminal_grad]
    rw [Finset.sum_coe_sort ν.supp (fun s : Vec k =>
      Real.exp (W.h s - ν.terminal W.h (WithLp.toLp 2 (0 : Fin k → ℝ))) * s p)]
    simp only [FiniteLaw.spinMean, FiniteLaw.terminal, Real.exp_sub, Real.exp_log hZ,
      PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h0 : inner ℝ s (WithLp.toLp 2 (0 : Fin k → ℝ)) = 0 := by
      rw [WithLp.toLp_zero, inner_zero_right]
    rw [h0, add_zero, div_eq_inv_mul]
    ring
  · have ht : Tame (pd p (W.F 1)) := Reg.mono (Finset.empty_subset _) ((W.bound 1 hL).mild.2 p)
    have h1 := (step_bound W.times.pos (W.times.le_one 0 hL.le) (W.B 0) (W.bound 1 hL)
      (W.step 0 hL)).2.1 p 0
    have h2 : W.chain.E (fun _ y => pd p (W.F 1) (W.S 1 y)) = pd p (W.F 0) 0 :=
      (W.E_S ht (show 1 ≤ L from hL)).trans h1.symm
    rw [← h2, ← W.chain.E_cond (i := 0) hL (b := fun s _ => (s : Vec k) p) fun _ => reg_const _]
    congr 1
    funext s y
    exact (W.cond_spin hL p y).symm

/-! ### The change of parameter and the direction of the covariances -/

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

private lemma siteTower_eq (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times L a)
    {Q Q' : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef) (hQ' : ∀ m, (Q' m).PosSemidef)
    {h h' : Vec k → ℝ} (hQQ : Q = Q') (hhh : h = h') :
    siteTower ν ha hQ h = siteTower ν ha hQ' h' := by
  subst hQQ; subst hhh; rfl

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

variable [NeZero k]

theorem unit_terminal (D : Mat k) (x : Vec k) :
    (unitLaw k).terminal (diagField D) x = Real.log (∑ i, Real.exp (x i - D i i / 2)) := by
  have hinj : Function.Injective fun i : Fin k => EuclideanSpace.single i (1 : ℝ) := by
    intro i j h
    by_contra hij
    have := congrFun (congrArg WithLp.ofLp h) i
    simp [hij] at this
  rw [FiniteLaw.terminal, unitLaw]
  simp only
  rw [Finset.sum_image fun i _ j _ h => hinj h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have h1 : inner ℝ (EuclideanSpace.single i (1 : ℝ)) x = x i := by
    rw [EuclideanSpace.inner_single_left]; simp
  have h2 : ∑ p, D p p * (EuclideanSpace.single i (1 : ℝ) : Vec k) p = D i i := by
    simp [Pi.single_apply]
  rw [h1, diagField, h2]
  ring

/-- The moments increase with the level, for every field. -/
theorem mom_increase (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times L a) {Q : ℕ → Mat k}
    (hQ : ∀ m, (Q m).PosDef) (h : Vec k → ℝ) :
    (∀ j ≤ L, (ν.mom a Q L h j).PosSemidef) ∧
      ∀ j < L, (ν.mom a Q L h (j + 1) - ν.mom a Q L h j).PosSemidef := by
  classical
  have hQ' := fun m => (hQ m).posSemidef
  let W : Tower ν L := siteTower ν ha hQ' h
  let X := W.chain
  let sp : Fin k → Chain.Fn (Fin L × Fin k) ν.supp := fun p s _ => (s : Vec k) p
  have tsp : ∀ p, Chain.TameS (sp p) := fun p _ => reg_const _
  -- the three kinds of Gram matrices
  have root_eq : ∀ p q, ν.mom a Q L h 0 p q = X.E fun _ _ => X.E (sp p) * X.E (sp q) := by
    intro p q
    rw [E_const, mom_eq_pull ν ha hQ' h (Nat.zero_le L)]
    change pd p (W.F 0) 0 * pd q (W.F 0) 0 = _
    rw [grad_root, grad_root]
  have level_eq : ∀ i < L, ∀ p q, ν.mom a Q L h (i + 1) p q =
      X.E fun _ y => X.cond i (sp p) y * X.cond i (sp q) y := by
    intro i hi p q
    have tp : ∀ p, Tame (pd p (W.F (i + 1))) := fun p =>
      Reg.mono (Finset.empty_subset _) ((W.bound (i + 1) hi).mild.2 p)
    rw [mom_eq_pull ν ha hQ' h (show i + 1 ≤ L from hi)]
    refine (W.E_S (φ := fun x => pd p (W.F (i + 1)) x * pd q (W.F (i + 1)) x)
      (Reg.mul (tp p) (tp q)) (show i + 1 ≤ L from hi)).symm.trans ?_
    congr 1
    funext s y
    rw [← W.cond_spin hi p y, ← W.cond_spin hi q y]
  have tcond : ∀ i < L, ∀ p, Chain.TameS (fun (_ : ν.supp) => X.cond i (sp p)) :=
    fun i hi p _ => X.cond_tame hi (tsp p)
  have troot : ∀ p, Chain.TameS (fun (_ : ν.supp) (_ : Fin L × Fin k → ℝ) => X.E (sp p)) :=
    fun p _ => reg_const _
  -- linear combinations
  let f : (Fin k → ℝ) → Chain.Fn (Fin L × Fin k) ν.supp := fun x s _ =>
    ∑ p, x p * (s : Vec k) p
  have tf : ∀ x, Chain.TameS (f x) := fun x _ => reg_const _
  have root_lin : ∀ x, ∑ p, x p * X.E (sp p) = X.E (f x) := fun x => by
    have h1 := E_fsum X Finset.univ (F := fun p s y => x p * sp p s y)
      fun p _ s => Reg.const_mul (tsp p s) _
    simp only [E_smul] at h1
    exact h1.symm
  have cond_lin : ∀ i x y, ∑ p, x p * X.cond i (sp p) y = X.cond i (f x) y := fun i x y =>
    (cond_const_sum X i (fun p s => (s : Vec k) p) x y).symm
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · cases j with
    | zero =>
      exact gram_psd X troot root_eq
    | succ i =>
      have hi : i < L := hj
      exact gram_psd X (tcond i hi) (level_eq i hi)
  · cases j with
    | zero =>
      refine gram_le X troot root_eq (tcond 0 hj) (level_eq 0 hj) fun x => ?_
      simp only [root_lin, cond_lin, E_const]
      rw [← X.E_cond (i := 0) hj (tf x)]
      exact E_sq_le X fun _ => X.cond_tame hj (tf x)
    | succ i =>
      have hi : i < L := by omega
      refine gram_le X (tcond i hi) (level_eq i hi) (tcond (i + 1) hj) (level_eq (i + 1) hj)
        fun x => ?_
      simp only [cond_lin]
      have h1 := X.E_cond_sq_le (i := i) (b := fun _ => X.cond (i + 1) (f x)) hi
        fun _ => X.cond_tame hj (tf x)
      have h2 : X.cond i (fun _ => X.cond (i + 1) (f x)) = X.cond i (f x) :=
        funext fun y => X.cond_cond (Nat.le_succ i) hj (tf x) y
      rw [h2] at h1
      exact h1

private lemma tot_seg (Q₀ Q₁ : ℕ → Mat k) (t : ℝ) (j : ℕ) :
    tot (segQ Q₀ Q₁ t) j = tot Q₀ j + t • (tot Q₁ j - tot Q₀ j) := by
  ext p q
  simp only [tot, segQ, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma diag_seg (D E : Mat k) (t : ℝ) :
    diagField (D + t • E) = fun s => diagField D s + t * diagField E s := by
  funext s
  simp only [diagField, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- On basis vectors a quadratic form is linear. -/
private lemma unit_form (D : Mat k) {s : Vec k} (hs : s ∈ (unitLaw k).supp) :
    ∑ p, ∑ q, D p q * (s p * s q) = -2 * diagField D s := by
  simp only [unitLaw, Finset.mem_image, Finset.mem_univ, true_and] at hs
  obtain ⟨i, rfl⟩ := hs
  simp [diagField, Pi.single_apply]
  ring

/-- The derivative of the compensated recursion along a segment. -/
theorem flow_slope {a : ℕ → ℝ} (ha : Times L a) {Q₀ Q₁ : ℕ → Mat k} (h₀ : ∀ m, (Q₀ m).PosDef)
    (h₁ : ∀ m, (Q₁ m).PosDef) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => climb a (segQ Q₀ Q₁ t)
        ((unitLaw k).terminal (diagField (tot (segQ Q₀ Q₁ t) L))) L 0 0)
      (-(∑ i ∈ Finset.range L, (a (i + 1) - a i) * dotM (tot Q₁ (i + 1) - tot Q₀ (i + 1))
        ((unitLaw k).mom a (segQ Q₀ Q₁ t) L (diagField (tot (segQ Q₀ Q₁ t) L)) (i + 1))) / 2) t := by
  set ν := unitLaw k
  set h : Vec k → ℝ := diagField (tot Q₀ L)
  set η : Vec k → ℝ := diagField (tot Q₁ L - tot Q₀ L)
  have hfield : ∀ u, diagField (tot (segQ Q₀ Q₁ u) L) = fun s => h s + u * η s := fun u => by
    rw [tot_seg, diag_seg]
  set Y := siteFlow ν ha h₀ h₁ h η
  set W := rotTower ν ha h₀ h₁ h η (theta t)
  let A : W.chain.Direction := Y.dir (theta t)
  have hd : HasDerivAt (fun t => climb a (segQ Q₀ Q₁ t)
      (ν.terminal (diagField (tot (segQ Q₀ Q₁ t) L))) L 0 0)
      ((Y.X (theta t)).E (Y.V (theta t))) t := by
    refine hasDerivAt_of_sin_sq ht (G := Y.φ) (fun u hu => ?_) (Y.deriv_one (theta t))
    have hval := siteFlow_value ν ha h₀ h₁ h η (theta u)
    rw [rotQ_theta Q₀ Q₁ hu] at hval
    refine Eq.trans ?_ hval.symm
    have : rotH h η (theta u) = diagField (tot (segQ Q₀ Q₁ u) L) := by
      rw [hfield]
      funext s
      simp only [rotH, sin_sq_theta hu]
    rw [this]
  convert hd using 1
  have hQ_t : ∀ m, (segQ Q₀ Q₁ t m).PosDef := fun m => by
    rw [← rotQ_theta Q₀ Q₁ ht]
    exact rotQ_posDef h₀ h₁ (theta t) m
  have hW : W = siteTower ν ha (fun m => (hQ_t m).posSemidef)
      (diagField (tot (segQ Q₀ Q₁ t) L)) := by
    refine siteTower_eq ν ha _ _ (rotQ_theta Q₀ Q₁ ht) ?_
    rw [hfield]
    funext s
    simp only [rotH, sin_sq_theta ht]
  have hdir : ∀ j, (2 : ℝ) • (cum Q₁ j - cum Q₀ j) = tot Q₁ j - tot Q₀ j := fun j => by
    simp only [cum, tot, smul_sub, smul_smul]
    norm_num
  have hV : W.chain.E (Y.V (theta t)) = W.chain.E (fun s _ => η s) + W.chain.E A.U := by
    have e : Y.V (theta t) = fun (s : ν.supp) y => η s + A.U s y := by
      funext s y
      rfl
    rw [e]
    exact E_add W.chain (fun _ => reg_const _) (W.chain.U_tame A)
  change _ = W.chain.E (Y.V (theta t))
  rw [hV, W.U_mean A]
  have hfirst : W.aplus A (L - 1) = tot Q₁ L - tot Q₀ L := by
    rw [← hdir]
    exact aplus_siteFlow_last ν ha h₀ h₁ h η (theta t)
  have hsec : dotM (tot Q₁ L - tot Q₀ L)
      (Matrix.of fun p q => W.chain.E fun s _ => (s : Vec k) p * (s : Vec k) q) =
      -2 * W.chain.E (fun s _ => η s) := by
    rw [← E_smul]
    have e : (fun (s : ν.supp) (_ : Fin L × Fin k → ℝ) => -2 * η s) =
        fun (s : ν.supp) (_ : Fin L × Fin k → ℝ) => ∑ p, ∑ q,
          (tot Q₁ L - tot Q₀ L) p q * ((s : Vec k) p * (s : Vec k) q) := by
      funext s y
      exact (unit_form _ s.2).symm
    rw [e, E_fsum W.chain _ fun p _ _ => reg_const _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [E_fsum W.chain _ fun q _ _ => reg_const _]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [E_smul, Matrix.of_apply]
  have hsum : ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) *
      dotM (W.aplus A i)
        (Matrix.of fun p q => W.pull
          (fun x => pd p (W.F (i + 1)) x * pd q (W.F (i + 1)) x) (i + 1) 0 0) =
      ∑ i ∈ Finset.range L, (a (i + 1) - a i) * dotM (tot Q₁ (i + 1) - tot Q₀ (i + 1))
        (ν.mom a (segQ Q₀ Q₁ t) L (diagField (tot (segQ Q₀ Q₁ t) L)) (i + 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiL : i < L := Finset.mem_range.mp hi
    have hap : W.aplus A i = tot Q₁ (i + 1) - tot Q₀ (i + 1) := by
      rw [← hdir]
      exact aplus_siteFlow ν ha h₀ h₁ h η (theta t) hiL
    have hmom : (Matrix.of fun p q => W.pull
        (fun x => pd p (W.F (i + 1)) x * pd q (W.F (i + 1)) x) (i + 1) 0 0) =
        ν.mom a (segQ Q₀ Q₁ t) L (diagField (tot (segQ Q₀ Q₁ t) L)) (i + 1) := by
      ext p q
      simp only [Matrix.of_apply]
      rw [hW]
      exact (mom_eq_pull ν ha (fun m => (hQ_t m).posSemidef) _ hiL p q).symm
    rw [hap, hmom]
    rfl
  rw [hfirst, hsec, hsum]
  ring

end SpinGlass.Aff
