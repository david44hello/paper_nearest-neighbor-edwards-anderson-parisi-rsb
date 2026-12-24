-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimNear
public import SpinGlass.Proofs.VarLine

/-! The moments of the conditional means increase with the level and are bounded by the
second moment of the law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Set Filter Topology
namespace SpinGlass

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

variable {k L : ℕ} (ν : FiniteLaw k) {a : ℕ → ℝ}

/-- At the root the gradient is the mean of the spin. -/
private theorem grad_root {ν : FiniteLaw k} (W : Tower ν L) (p : Fin k) :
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

theorem index_order_posDef (ha : Times L a) {Q : ℕ → Mat k} (hQ : ∀ m, (Q m).PosDef)
    {h : Vec k → ℝ} (hh : ν.IsMin a Q L h) :
    (∀ j ≤ L, (ν.mom a Q L h j).PosSemidef ∧ (ν.second - ν.mom a Q L h j).PosSemidef) ∧
    ∀ j < L, (ν.mom a Q L h (j + 1) - ν.mom a Q L h j).PosSemidef := by
  classical
  have hQ' := fun m => (hQ m).posSemidef
  let W : Tower ν L := siteTower ν ha hQ' h
  let X := W.chain
  have hlaw : W.SpinLaw := spinLaw_of_isMin ν ha hQ hh
  let sp : Fin k → Chain.Fn (Fin L × Fin k) ν.supp := fun p s _ => (s : Vec k) p
  have tsp : ∀ p, Chain.TameS (sp p) := fun p _ => reg_const _
  -- the three kinds of Gram matrices
  have second_eq : ∀ p q, ν.second p q = X.E fun s y => sp p s y * sp q s y := by
    intro p q
    have e : (fun s y => sp p s y * sp q s y) = fun (s : ν.supp) (_ : Fin L × Fin k → ℝ) =>
        ∑ t : ν.supp, ((t : Vec k) p * (t : Vec k) q) * if s = t then 1 else 0 := by
      funext s y
      simp [sp]
    rw [e, E_fsum X _ fun t _ s => reg_const _]
    have e2 : ∀ t : ν.supp, X.E (fun s _ => ((t : Vec k) p * (t : Vec k) q) *
        if s = t then 1 else 0) = ν.weight t * ((t : Vec k) p * (t : Vec k) q) := fun t => by
      rw [E_smul X _ (fun s _ => if s = t then 1 else 0), hlaw t, mul_comm]
    simp only [e2]
    rw [Finset.sum_coe_sort ν.supp fun t : Vec k => ν.weight t * (t p * t q)]
    simp [FiniteLaw.second, outer, Matrix.sum_apply]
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
      refine ⟨gram_psd X troot root_eq, gram_le X troot root_eq tsp second_eq fun x => ?_⟩
      simp only [root_lin, E_const]
      exact E_sq_le X (tf x)
    | succ i =>
      have hi : i < L := hj
      refine ⟨gram_psd X (tcond i hi) (level_eq i hi),
        gram_le X (tcond i hi) (level_eq i hi) tsp second_eq fun x => ?_⟩
      simp only [cond_lin]
      exact X.E_cond_sq_le hi (tf x)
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

theorem posSemidef_of_tendsto {A : ℕ → Mat k} {A₀ : Mat k} (hA : Tendsto A atTop (𝓝 A₀))
    (h : ∀ n, (A n).PosSemidef) : A₀.PosSemidef := by
  have entry : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (A₀ i j)) := fun i j =>
    ((continuous_apply_apply i j).tendsto _).comp hA
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    refine tendsto_nhds_unique (entry j i) ((entry i j).congr fun n => ?_)
    have := congrFun (congrFun (h n).1 i) j
    simpa using this.symm
  · have hl : Tendsto (fun n => star x ⬝ᵥ (A n).mulVec x) atTop (𝓝 (star x ⬝ᵥ A₀.mulVec x)) := by
      simp only [dotProduct, Matrix.mulVec]
      exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun j _ =>
        (entry i j).mul_const _).const_mul _
    exact ge_of_tendsto' hl fun n => (h n).dotProduct_mulVec_nonneg x

theorem index_order (ha : Times₀ L a) {Q₀ : ℕ → Mat k} (h₀ : ∀ m, (Q₀ m).PosSemidef)
    {h : Vec k → ℝ} (hh : ν.IsMin a Q₀ L h) :
    (∀ j ≤ L, (ν.mom a Q₀ L h j).PosSemidef ∧ (ν.second - ν.mom a Q₀ L h j).PosSemidef) ∧
    ∀ j < L, (ν.mom a Q₀ L h (j + 1) - ν.mom a Q₀ L h j).PosSemidef := by
  have ht : ∀ _ : ℕ, (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 := fun _ => ⟨le_rfl, zero_le_one⟩
  have pd : ∀ n m, (segQ (nearQ Q₀ n) (nearQ Q₀ n) 0 m).PosDef := fun n m => by
    rw [segQ_zero]; exact nearQ_posDef h₀ n m
  choose g hg using fun n => ν.exists_isMin (L := L) (a := nearTimes a n)
    (fun m hm => ((nearTimes_times ha n).pos_all m hm.le).le) (segQ (nearQ Q₀ n) (nearQ Q₀ n) 0)
  have lim := (near_psi ν ha h₀ h₀ (t := fun _ => 0) ht ⟨le_rfl, zero_le_one⟩ tendsto_const_nhds hg
    (by rw [segQ_zero]; exact hh)).2
  rw [segQ_zero] at lim
  have ord := fun n => index_order_posDef ν (nearTimes_times ha n) (pd n) (hg n)
  refine ⟨fun j hj => ⟨posSemidef_of_tendsto (lim j hj) fun n => ((ord n).1 j hj).1,
    posSemidef_of_tendsto ((lim j hj).const_sub ν.second) fun n => ((ord n).1 j hj).2⟩,
    fun j hj => posSemidef_of_tendsto ((lim (j + 1) hj).sub (lim j hj.le)) fun n => (ord n).2 j hj⟩

end SpinGlass
