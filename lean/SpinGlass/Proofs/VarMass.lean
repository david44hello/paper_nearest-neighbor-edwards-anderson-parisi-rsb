-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RecChain
public import SpinGlass.Proofs.ChainScore

/-! Size of the terminal position under the tilted law, and a lower bound of the
terminal probabilities. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Tower
variable {k : ℕ} {ν : FiniteLaw k} {L : ℕ} (W : Tower ν L)

/-- The law of the spin is `ν`. -/
def SpinLaw : Prop :=
  ∀ s : ν.supp, W.chain.E (fun t _ => if t = s then 1 else 0) = ν.weight s

private lemma abs_sum_mul_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    |∑ i ∈ s, a i * b i| ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have ha : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul ha]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s a b)

private lemma sqrt_sum_add_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have ha : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ i ∈ s, a i * b i ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) :=
    (le_abs_self _).trans (abs_sum_mul_le s a b)
  have hsq : ∑ i ∈ s, (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2 := by
    have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
        (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + ∑ i ∈ s, b i ^ 2 := by
      calc ∑ i ∈ s, (a i + b i) ^ 2
          = ∑ i ∈ s, (a i ^ 2 + 2 * (a i * b i) + b i ^ 2) :=
              Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i ∈ s, a i ^ 2) + (∑ i ∈ s, 2 * (a i * b i)) + ∑ i ∈ s, b i ^ 2 := by
              simp [Finset.sum_add_distrib]
        _ = _ := by rw [Finset.mul_sum]
    rw [hexp, add_sq, mul_assoc, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith
  calc Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma sqrt_sum_finset_sum_le {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : κ → ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (∑ j ∈ t, f j i) ^ 2) ≤
      ∑ j ∈ t, Real.sqrt (∑ i ∈ s, f j i ^ 2) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hrew : (∑ i ∈ s, (∑ j ∈ insert a t, f j i) ^ 2) =
        ∑ i ∈ s, (f a i + ∑ j ∈ t, f j i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.sum_insert ha]
    rw [hrew, Finset.sum_insert ha]
    exact (sqrt_sum_add_le s (f a) (fun i => ∑ j ∈ t, f j i)).trans (add_le_add le_rfl ih)

private lemma real_inner_eq_mul (a b : ℝ) : inner ℝ a b = a * b := by
  rw [RCLike.inner_apply]
  simp <;> ring

private lemma inner_toLp (s : Vec k) (x : Fin k → ℝ) :
    inner ℝ s (WithLp.toLp 2 x) = ∑ p : Fin k, s p * x p := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [real_inner_eq_mul]

private lemma vec_norm_eq (v : Vec k) : ‖v‖ = Real.sqrt (∑ p : Fin k, v p ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.norm_eq_abs]
  exact sq_abs _

private lemma radius_nonneg (ν : FiniteLaw k) : 0 ≤ ν.radius := by
  rcases ν.nonempty with ⟨s, hs⟩
  exact (norm_nonneg s).trans (Finset.le_sup' (fun t => ‖t‖) hs)

private lemma spin_norm_le (s : ν.supp) :
    Real.sqrt (∑ p : Fin k, (s : Vec k) p ^ 2) ≤ ν.radius := by
  rw [← vec_norm_eq (s : Vec k)]
  exact Finset.le_sup' (fun t => ‖t‖) s.2

private lemma mul_log_ge_tangent {p n : ℝ} (hp : 0 < p) (hn : 0 < n) :
    p * Real.log n + p - n ≤ p * Real.log p := by
  have h1 : Real.log (n / p) + 1 ≤ n / p := by
    have := Real.add_one_le_exp (Real.log (n / p))
    rwa [Real.exp_log (div_pos hn hp)] at this
  have h2 : p * (Real.log (n / p) + 1) ≤ p * (n / p) :=
    mul_le_mul_of_nonneg_left h1 hp.le
  rw [Real.log_div hn.ne' hp.ne', mul_div_cancel₀ n hp.ne'] at h2
  linarith [show p * (Real.log n - Real.log p + 1) = p * Real.log n - p * Real.log p + p by ring]

private lemma pd_const {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (α : ι) (y : ι → ℝ) : pd α (fun _ : ι → ℝ => c) y = 0 := by
  simp [pd, (hasFDerivAt_const c y).fderiv]

private lemma pd_const_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun y => c * f y) y = c * pd α f y := by
  rw [pd_mul contDiff_const hf α y, pd_const, zero_mul, zero_add]

private lemma pd_neg {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (α : ι) (y : ι → ℝ) :
    pd α (fun y => -f y) y = -pd α f y := by
  have h : (fun y => -f y) = fun y => (-1 : ℝ) * f y := funext fun y => by ring
  rw [h, pd_const_mul hf, neg_one_mul]

private lemma pd_sub {ι : Type} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (α : ι) (y : ι → ℝ) :
    pd α (fun y => f y - g y) y = pd α f y - pd α g y := by
  have h : (fun y => f y - g y) = fun y => f y + (-g y) := funext fun y => sub_eq_add_neg _ _
  rw [h, pd_add hf hg.neg α y, pd_neg hg α y, sub_eq_add_neg]

private lemma contDiff_finset_sum {ι : Type} [Fintype ι] {σ : Type*}
    (s : Finset σ) {F : σ → (ι → ℝ) → ℝ} (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i)) :
    ContDiff ℝ 1 (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : ι → ℝ => (0 : ℝ)))
  | insert a s ha ih =>
    have hrew : (fun y => ∑ i ∈ insert a s, F i y) = fun y => F a y + ∑ i ∈ s, F i y :=
      funext fun y => Finset.sum_insert ha
    rw [hrew]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma pd_finset_sum {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type*}
    (s : Finset σ) {F : σ → (ι → ℝ) → ℝ} (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i))
    (α : ι) (y : ι → ℝ) :
    pd α (fun y => ∑ i ∈ s, F i y) y = ∑ i ∈ s, pd α (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pd_const (0 : ℝ) α y
  | insert a s ha ih =>
    have hrew : (fun y => ∑ i ∈ insert a s, F i y) = fun y => F a y + ∑ i ∈ s, F i y :=
      funext fun y => Finset.sum_insert ha
    have hFa : ContDiff ℝ 1 (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ContDiff ℝ 1 (fun y => ∑ i ∈ s, F i y) :=
      contDiff_finset_sum s fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [hrew, pd_add hFa hFs α y, Finset.sum_insert ha,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_line {g : (Fin k → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (x v : Fin k → ℝ) (t : ℝ) :
    HasDerivAt (fun s => g (fun q => x q + s * v q))
      (∑ q : Fin k, v q * pd q g (fun q => x q + t * v q)) t := by
  have hγ : HasDerivAt (fun s : ℝ => fun q : Fin k => x q + s * v q) v t := by
    rw [hasDerivAt_pi]
    intro q
    simpa using (hasDerivAt_id t).mul_const (v q)
  have hfg := (hg.differentiable (by simp) (fun q => x q + t * v q)).hasFDerivAt.comp_hasDerivAt t hγ
  have hv : v = ∑ q : Fin k, v q • Pi.single q (1 : ℝ) := by
    ext p
    rw [Finset.sum_apply, Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      simp [Pi.single_eq_of_ne (Ne.symm hqp)]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have heq : fderiv ℝ g (fun q => x q + t * v q) v =
      ∑ q : Fin k, v q * pd q g (fun q => x q + t * v q) := by
    calc fderiv ℝ g (fun q => x q + t * v q) v
        = fderiv ℝ g (fun q => x q + t * v q) (∑ q : Fin k, v q • Pi.single q (1 : ℝ)) :=
            congrArg (fderiv ℝ g (fun q => x q + t * v q)) hv
      _ = ∑ q : Fin k, v q * pd q g (fun q => x q + t * v q) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [map_smul, smul_eq_mul, pd]
  rw [← heq]
  exact hfg

private lemma hessBound_grad_norm_le {R : ℝ} {F : (Fin k → ℝ) → ℝ}
    (hF : HessBound R F) (hR : 0 ≤ R) (x : Fin k → ℝ) :
    Real.sqrt (∑ i : Fin k, pd i F x ^ 2) ≤ R := by
  have hN_nonneg : 0 ≤ ∑ i : Fin k, pd i F x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases h0 : ∑ i : Fin k, pd i F x ^ 2 = 0
  · rw [h0, Real.sqrt_zero]; exact hR
  · have hpos : 0 < ∑ i : Fin k, pd i F x ^ 2 := lt_of_le_of_ne hN_nonneg (Ne.symm h0)
    have hupper := hF.upper (fun i => pd i F x) x
    have hlower := hF.lower (fun i => pd i F x) x
    have hgrad : gradForm F (fun i => pd i F x) x = ∑ i : Fin k, pd i F x ^ 2 :=
      Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [hgrad] at hupper
    have hmul : (∑ i : Fin k, pd i F x ^ 2) * (∑ i : Fin k, pd i F x ^ 2) ≤
        R ^ 2 * ∑ i : Fin k, pd i F x ^ 2 := by
      rw [← sq]; linarith
    have hle : ∑ i : Fin k, pd i F x ^ 2 ≤ R ^ 2 := le_of_mul_le_mul_right hmul hpos
    calc Real.sqrt (∑ i : Fin k, pd i F x ^ 2)
        ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hle
      _ = R := Real.sqrt_sq hR

private lemma hessBound_convex {R : ℝ} {F : (Fin k → ℝ) → ℝ} (hF : HessBound R F)
    (x z : Fin k → ℝ) :
    F x + ∑ p : Fin k, pd p F x * (z p - x p) ≤ F z := by
  let v : Fin k → ℝ := fun p => z p - x p
  let φ : ℝ → ℝ := fun t => F (fun p => x p + t * v p)
  let φ' : ℝ → ℝ := fun t => ∑ p : Fin k, v p * pd p F (fun q => x q + t * v q)
  let φ'' : ℝ → ℝ := fun t => hessForm F v (fun q => x q + t * v q)
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := fun t =>
    hasDerivAt_line (hF.mild.contDiff 1) x v t
  have hφ' : ∀ t, HasDerivAt φ' (φ'' t) t := by
    intro t
    have hsum := hasDerivAt_finset_sum (Finset.univ : Finset (Fin k))
      (fun p s => v p * pd p F (fun q => x q + s * v q))
      (fun p => v p * ∑ q : Fin k, v q * pd q (pd p F) (fun r => x r + t * v r))
      t (fun p _ => (hasDerivAt_line ((hF.mild.2 p).contDiff 1) x v t).const_mul (v p))
    have heq : (∑ p : Fin k, v p * ∑ q : Fin k, v q * pd q (pd p F) (fun r => x r + t * v r)) =
        φ'' t := by
      simp only [φ'', hessForm, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rwa [heq] at hsum
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
  have hφ'_cont : Continuous φ' := continuous_iff_continuousAt.mpr fun t => (hφ' t).continuousAt
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one hφ_cont.continuousOn
    (fun t _ => hφ t)
  obtain ⟨d, _, hd_eq⟩ := exists_hasDerivAt_eq_slope φ' φ'' hc.1 hφ'_cont.continuousOn
    (fun t _ => hφ' t)
  have hnonneg : 0 ≤ φ'' d := hF.lower v _
  have hdiff : 0 ≤ φ' c - φ' 0 := by
    have h1 : 0 ≤ (φ' c - φ' 0) / c := by simpa [hd_eq] using hnonneg
    have h2 := mul_nonneg h1 hc.1.le
    rwa [div_mul_cancel₀ _ hc.1.ne'] at h2
  have hφ0 : φ 0 = F x := by simp [φ]
  have hφ1 : φ 1 = F z := by
    simp only [φ, v]
    congr 1; ext p; ring
  have hφ'0 : φ' 0 = ∑ p : Fin k, pd p F x * (z p - x p) := by
    simp only [φ', v, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [sub_zero, div_one, hφ0, hφ1] at hc_eq
  linarith

private lemma E_one : W.chain.E (fun _ _ => 1) = 1 := by
  simpa [Chain.E] using W.chain.total

private lemma E_nonneg {b : Chain.Fn (Fin L × Fin k) ν.supp} (hb : ∀ s y, 0 ≤ b s y) :
    0 ≤ W.chain.E b :=
  Finset.sum_nonneg fun s _ =>
    integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le (hb s y)

private lemma E_mono {b b' : Chain.Fn (Fin L × Fin k) ν.supp}
    (hb : ∀ s, Integrable (fun y => Real.exp (W.J s y) * b s y) (stdG (Fin L × Fin k)))
    (hb' : ∀ s, Integrable (fun y => Real.exp (W.J s y) * b' s y) (stdG (Fin L × Fin k)))
    (hle : ∀ s y, b s y ≤ b' s y) :
    W.chain.E b ≤ W.chain.E b' :=
  Finset.sum_le_sum fun s _ =>
    integral_mono (hb s) (hb' s) fun y =>
      mul_le_mul_of_nonneg_left (hle s y) (Real.exp_pos _).le

private lemma E_add {b b' : Chain.Fn (Fin L × Fin k) ν.supp}
    (hb : ∀ s, Integrable (fun y => Real.exp (W.J s y) * b s y) (stdG (Fin L × Fin k)))
    (hb' : ∀ s, Integrable (fun y => Real.exp (W.J s y) * b' s y) (stdG (Fin L × Fin k))) :
    W.chain.E (fun s y => b s y + b' s y) = W.chain.E b + W.chain.E b' := by
  simp only [Chain.E, mul_add]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => integral_add (hb s) (hb' s)

private lemma E_sub {b b' : Chain.Fn (Fin L × Fin k) ν.supp}
    (hb : ∀ s, Integrable (fun y => Real.exp (W.J s y) * b s y) (stdG (Fin L × Fin k)))
    (hb' : ∀ s, Integrable (fun y => Real.exp (W.J s y) * b' s y) (stdG (Fin L × Fin k))) :
    W.chain.E (fun s y => b s y - b' s y) = W.chain.E b - W.chain.E b' := by
  simp only [Chain.E, mul_sub]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => integral_sub (hb s) (hb' s)

private lemma E_const_mul (c : ℝ) (b : Chain.Fn (Fin L × Fin k) ν.supp) :
    W.chain.E (fun s y => c * b s y) = c * W.chain.E b := by
  simp only [Chain.E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (fun y => Real.exp (W.J s y) * (c * b s y)) =
      fun y => c * (Real.exp (W.J s y) * b s y) := funext fun y => by ring
  change ∫ y, Real.exp (W.J s y) * (c * b s y) ∂stdG (Fin L × Fin k) =
    c * ∫ y, Real.exp (W.J s y) * b s y ∂stdG (Fin L × Fin k)
  rw [h, integral_const_mul]

private lemma E_const (c : ℝ) : W.chain.E (fun _ _ => c) = c := by
  have h : (fun (_ : ν.supp) (_ : Fin L × Fin k → ℝ) => c) = fun _ _ => c * 1 := by
    ext; ring
  rw [h, W.E_const_mul, W.E_one, mul_one]

private lemma E_finset_sum {κ : Type} (t : Finset κ) (F : κ → Chain.Fn (Fin L × Fin k) ν.supp)
    (hF : ∀ i ∈ t, Chain.TameS (F i)) :
    W.chain.E (fun s y => ∑ i ∈ t, F i s y) = ∑ i ∈ t, W.chain.E (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Chain.E]
  | insert a t ha ih =>
    have hFa : Chain.TameS (F a) := hF a (Finset.mem_insert_self a t)
    have hFt : Chain.TameS (fun s y => ∑ i ∈ t, F i s y) := fun s =>
      Reg.sum t fun i hi => hF i (Finset.mem_insert_of_mem hi) s
    have hrew : (fun s y => ∑ i ∈ insert a t, F i s y) =
        fun s y => F a s y + ∑ i ∈ t, F i s y := by
      ext s y; exact Finset.sum_insert ha
    rw [hrew, W.E_add (W.chain.integrable_E hFa) (W.chain.integrable_E hFt),
      Finset.sum_insert ha, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma E_ite_eq (s : ν.supp) (φ : (Fin L × Fin k → ℝ) → ℝ) :
    W.chain.E (fun t y => if t = s then φ y else 0) =
      ∫ y, Real.exp (W.J s y) * φ y ∂stdG (Fin L × Fin k) := by
  change ∑ t : ν.supp, ∫ y, Real.exp (W.J t y) * (if t = s then φ y else 0) ∂stdG (Fin L × Fin k) = _
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts; simp [hts]
  · intro hs; exact absurd (Finset.mem_univ s) hs

private lemma E_ibp {b : Chain.Fn (Fin L × Fin k) ν.supp} (hb : Chain.TameS b)
    (α : Fin L × Fin k) :
    W.chain.E (fun s y => y α * b s y) =
      W.chain.E (fun s y => pd α (b s) y + b s y * W.chain.p α s y) := by
  simp only [Chain.E]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hJ : Mild ∅ (W.J s) := W.chain.mild_J s
  have hExp : Tame (fun y => Real.exp (W.J s y)) := hJ.exp_tame
  have hprod : Tame (fun y => Real.exp (W.J s y) * b s y) := hExp.mul (hb s)
  have hibp := hprod.ibp α
  have hL : (fun y => Real.exp (W.J s y) * (y α * b s y)) =
      fun y => y α * (Real.exp (W.J s y) * b s y) := funext fun y => by ring
  have hR : (fun y => pd α (fun y => Real.exp (W.J s y) * b s y) y) =
      fun y => Real.exp (W.J s y) * (pd α (b s) y + b s y * W.chain.p α s y) := by
    ext y
    rw [pd_mul (hExp.contDiff 1) ((hb s).contDiff 1) α y, pd_exp (hJ.contDiff 1) α y]
    change Real.exp (W.J s y) * pd α (W.J s) y * b s y + Real.exp (W.J s y) * pd α (b s) y =
      Real.exp (W.J s y) * (pd α (b s) y + b s y * pd α (W.J s) y)
    ring
  change ∫ y, Real.exp (W.J s y) * (y α * b s y) ∂stdG (Fin L × Fin k) =
    ∫ y, Real.exp (W.J s y) * (pd α (b s) y + b s y * W.chain.p α s y) ∂stdG (Fin L × Fin k)
  rw [hL, ← hibp, hR]

private def smat (m : ℕ) (α : Fin L × Fin k) (i : Fin k) : ℝ :=
  if (α.1 : ℕ) < m then W.B α.1 i α.2 else 0

private lemma S_eq_affine (m : ℕ) (y : Fin L × Fin k → ℝ) :
    W.S m y = affine (W.smat m) 0 y := by
  ext i
  simp only [S, affine, smat, Pi.zero_apply, zero_add]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> ring

private lemma S_L_apply (y : Fin L × Fin k → ℝ) (i : Fin k) :
    W.S L y i = ∑ α : Fin L × Fin k, W.B α.1 i α.2 * y α := by
  simp only [S]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [if_pos α.1.2]

private lemma S_coord_mild (m : ℕ) (i : Fin k) :
    Mild (∅ : Finset (Fin L × Fin k)) (fun y => W.S m y i) := by
  have h : (fun y => W.S m y i) = fun y => ∑ α : Fin L × Fin k, W.smat m α i * y α := by
    ext y
    rw [W.S_eq_affine]
    simp [affine]
  rw [h]
  exact Mild.sum Finset.univ fun α _ => (mild_coord α).const_mul (W.smat m α i)

private lemma S_coord_tame (m : ℕ) (i : Fin k) : Tame (fun y => W.S m y i) :=
  (W.S_coord_mild m i).tame

private lemma pd_S_L (α : Fin L × Fin k) (i : Fin k) (y : Fin L × Fin k → ℝ) :
    pd α (fun y => W.S L y i) y = W.B α.1 i α.2 := by
  have h : (fun y => W.S L y i) = fun y => ∑ β : Fin L × Fin k, W.B β.1 i β.2 * y β :=
    funext fun z => W.S_L_apply z i
  rw [h, pd_finset_sum Finset.univ
    (fun β _ => contDiff_const.mul ((mild_coord (W := (∅ : Finset _)) β).contDiff 1))]
  rw [Finset.sum_eq_single α]
  · rw [pd_const_mul ((mild_coord (W := (∅ : Finset _)) α).contDiff 1), pd_coord, if_pos rfl,
      mul_one]
  · intro β _ hβα
    rw [pd_const_mul ((mild_coord (W := (∅ : Finset _)) β).contDiff 1), pd_coord,
      if_neg (Ne.symm hβα), mul_zero]
  · intro hα; exact absurd (Finset.mem_univ α) hα

private lemma F_comp_S_contDiff {m : ℕ} (hm : m ≤ L) :
    ContDiff ℝ 1 (fun y => W.F m (W.S m y)) := by
  have h : (fun y => W.F m (W.S m y)) = fun y => W.F m (affine (W.smat m) 0 y) :=
    funext fun y => by rw [W.S_eq_affine]
  rw [h]
  exact ((W.bound m hm).mild.tame.comp_affine (W.smat m) 0).contDiff 1

private lemma pd_F_comp_S {m : ℕ} (hm : m ≤ L) (α : Fin L × Fin k) (y : Fin L × Fin k → ℝ) :
    pd α (fun y => W.F m (W.S m y)) y =
      ∑ i : Fin k, W.smat m α i * pd i (W.F m) (W.S m y) := by
  have h : (fun y => W.F m (W.S m y)) = fun y => W.F m (affine (W.smat m) 0 y) :=
    funext fun y => by rw [W.S_eq_affine]
  rw [h, pd_comp_affine ((W.bound m hm).mild.contDiff 1) (W.smat m) 0 α y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← W.S_eq_affine]

private def q (l : ℕ) (s : ν.supp) (y : Fin L × Fin k → ℝ) (i : Fin k) : ℝ :=
  (s : Vec k) i -
    ∑ m ∈ Finset.range L,
      if l ≤ m then (W.a (m + 1) - W.a m) * pd i (W.F (m + 1)) (W.S (m + 1) y) else 0

private lemma p_eq_sum_q (α : Fin L × Fin k) (s : ν.supp) (y : Fin L × Fin k → ℝ) :
    W.chain.p α s y = ∑ i : Fin k, W.B α.1 i α.2 * W.q α.1 s y i := by
  change pd α (fun y =>
    (W.h s + ∑ i : Fin k, (s : Vec k) i * W.S L y i) -
      (∑ m ∈ Finset.range L, (W.a (m + 1) - W.a m) * W.F (m + 1) (W.S (m + 1) y)) -
      W.a 0 * W.F 0 0) y = _
  have h1 : ContDiff ℝ 1 (fun _ : Fin L × Fin k → ℝ => W.h s) := contDiff_const
  have h2 : ContDiff ℝ 1 (fun y : Fin L × Fin k → ℝ => ∑ i : Fin k, (s : Vec k) i * W.S L y i) :=
    contDiff_finset_sum Finset.univ fun i _ =>
      contDiff_const.mul ((W.S_coord_mild L i).contDiff 1)
  have h3 : ContDiff ℝ 1 (fun y : Fin L × Fin k → ℝ =>
      ∑ m ∈ Finset.range L, (W.a (m + 1) - W.a m) * W.F (m + 1) (W.S (m + 1) y)) :=
    contDiff_finset_sum (Finset.range L) fun m hm =>
      contDiff_const.mul (W.F_comp_S_contDiff (Nat.succ_le_of_lt (Finset.mem_range.mp hm)))
  have h4 : ContDiff ℝ 1 (fun _ : Fin L × Fin k → ℝ => W.a 0 * W.F 0 0) := contDiff_const
  rw [pd_sub ((h1.add h2).sub h3) h4 α y, pd_const, sub_zero,
    pd_sub (h1.add h2) h3 α y, pd_add h1 h2 α y, pd_const, zero_add]
  have hpd2 : pd α (fun y => ∑ i : Fin k, (s : Vec k) i * W.S L y i) y =
      ∑ i : Fin k, (s : Vec k) i * W.B α.1 i α.2 := by
    rw [pd_finset_sum Finset.univ (fun i _ => contDiff_const.mul ((W.S_coord_mild L i).contDiff 1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_const_mul ((W.S_coord_mild L i).contDiff 1), W.pd_S_L]
  have hpd3 : pd α (fun y =>
      ∑ m ∈ Finset.range L, (W.a (m + 1) - W.a m) * W.F (m + 1) (W.S (m + 1) y)) y =
      ∑ m ∈ Finset.range L, ∑ i : Fin k,
        (W.a (m + 1) - W.a m) * (W.smat (m + 1) α i * pd i (W.F (m + 1)) (W.S (m + 1) y)) := by
    rw [pd_finset_sum (Finset.range L) (fun m hm =>
      contDiff_const.mul (W.F_comp_S_contDiff (Nat.succ_le_of_lt (Finset.mem_range.mp hm))))]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m + 1 ≤ L := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
    rw [pd_const_mul (W.F_comp_S_contDiff hm'), W.pd_F_comp_S hm', Finset.mul_sum]
  rw [hpd2, hpd3, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [q, smat, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hiff : (α.1 : ℕ) < m + 1 ↔ (α.1 : ℕ) ≤ m := Nat.lt_succ_iff
    simp only [hiff]
    split_ifs <;> ring

private lemma q_norm_le (l : ℕ) (s : ν.supp) (y : Fin L × Fin k → ℝ) :
    Real.sqrt (∑ i : Fin k, W.q l s y i ^ 2) ≤ 2 * ν.radius := by
  let g : ℕ → Fin k → ℝ := fun m i =>
    if l ≤ m then (W.a (m + 1) - W.a m) * pd i (W.F (m + 1)) (W.S (m + 1) y) else 0
  have hq_rew : (∑ i : Fin k, W.q l s y i ^ 2) =
      ∑ i : Fin k, ((s : Vec k) i + (-∑ m ∈ Finset.range L, g m i)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by simp only [q, g]; ring
  rw [hq_rew]
  have htri := sqrt_sum_add_le Finset.univ (fun i => (s : Vec k) i)
    (fun i => -∑ m ∈ Finset.range L, g m i)
  have h1 : Real.sqrt (∑ i : Fin k, (s : Vec k) i ^ 2) ≤ ν.radius := spin_norm_le s
  have h2 : Real.sqrt (∑ i : Fin k, (-∑ m ∈ Finset.range L, g m i) ^ 2) ≤ ν.radius := by
    simp only [neg_sq]
    have hstep : ∀ m ∈ Finset.range L,
        Real.sqrt (∑ i : Fin k, g m i ^ 2) ≤ (W.a (m + 1) - W.a m) * ν.radius := by
      intro m hm'
      have hm : m < L := Finset.mem_range.mp hm'
      have hdel : 0 ≤ W.a (m + 1) - W.a m := sub_nonneg.mpr (W.times.inc m hm).le
      by_cases hlm : l ≤ m
      · have hsq : ∑ i : Fin k, g m i ^ 2 =
            (W.a (m + 1) - W.a m) ^ 2 * ∑ i : Fin k, pd i (W.F (m + 1)) (W.S (m + 1) y) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [g, if_pos hlm, mul_pow]
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdel]
        exact mul_le_mul_of_nonneg_left
          (hessBound_grad_norm_le (W.bound (m + 1) (Nat.succ_le_of_lt hm)) (radius_nonneg ν) _)
          hdel
      · have hsq : ∑ i : Fin k, g m i ^ 2 = 0 := by simp [g, hlm]
        rw [hsq, Real.sqrt_zero]
        exact mul_nonneg hdel (radius_nonneg ν)
    calc Real.sqrt (∑ i : Fin k, (∑ m ∈ Finset.range L, g m i) ^ 2)
        ≤ ∑ m ∈ Finset.range L, Real.sqrt (∑ i : Fin k, g m i ^ 2) :=
          sqrt_sum_finset_sum_le Finset.univ (Finset.range L) g
      _ ≤ ∑ m ∈ Finset.range L, (W.a (m + 1) - W.a m) * ν.radius :=
          Finset.sum_le_sum hstep
      _ = (∑ m ∈ Finset.range L, (W.a (m + 1) - W.a m)) * ν.radius := by
          rw [← Finset.sum_mul]
      _ ≤ W.a L * ν.radius := mul_le_mul_of_nonneg_right (W.sum_del_le L) (radius_nonneg ν)
      _ = ν.radius := by rw [W.times.top, one_mul]
  linarith

private def u (s : ν.supp) (y : Fin L × Fin k → ℝ) (p : Fin k) : ℝ :=
  ∑ α : Fin L × Fin k, W.B α.1 p α.2 * W.chain.p α s y

private lemma u_tame (p : Fin k) : Chain.TameS (fun s y => W.u s y p) := fun s =>
  Reg.sum Finset.univ fun α _ => (W.chain.tame_p α s).const_mul (W.B α.1 p α.2)

private lemma u_norm_le (s : ν.supp) (y : Fin L × Fin k → ℝ) :
    Real.sqrt (∑ p : Fin k, W.u s y p ^ 2) ≤ 2 * ν.radius * W.total := by
  let v : Fin L → Fin k → ℝ := fun l p =>
    ∑ j : Fin k, W.B l p j * ∑ i : Fin k, W.B l i j * W.q l s y i
  have hu : ∀ p : Fin k, W.u s y p = ∑ l : Fin L, v l p := by
    intro p
    simp only [u, v]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    rw [W.p_eq_sum_q (l, j) s y]
  have hv_norm : ∀ l : Fin L, Real.sqrt (∑ p : Fin k, v l p ^ 2) ≤
      (2 * ν.radius) * ∑ p : Fin k, ∑ j : Fin k, W.B l p j ^ 2 := by
    intro l
    let w : Fin k → ℝ := fun j => ∑ i : Fin k, W.B l i j * W.q l s y i
    have hB_nonneg : 0 ≤ ∑ p : Fin k, ∑ j : Fin k, W.B l p j ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hw_sq : ∑ j : Fin k, w j ^ 2 ≤
        (∑ i : Fin k, ∑ j : Fin k, W.B l i j ^ 2) * (∑ i : Fin k, W.q l s y i ^ 2) := by
      calc ∑ j : Fin k, w j ^ 2
          ≤ ∑ j : Fin k, (∑ i : Fin k, W.B l i j ^ 2) * (∑ i : Fin k, W.q l s y i ^ 2) :=
            Finset.sum_le_sum fun j _ =>
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => W.B l i j) (fun i => W.q l s y i)
        _ = (∑ j : Fin k, ∑ i : Fin k, W.B l i j ^ 2) * (∑ i : Fin k, W.q l s y i ^ 2) := by
            rw [← Finset.sum_mul]
        _ = (∑ i : Fin k, ∑ j : Fin k, W.B l i j ^ 2) * (∑ i : Fin k, W.q l s y i ^ 2) := by
            rw [Finset.sum_comm]
    have hv_sq : ∑ p : Fin k, v l p ^ 2 ≤
        (∑ p : Fin k, ∑ j : Fin k, W.B l p j ^ 2) ^ 2 * (∑ i : Fin k, W.q l s y i ^ 2) := by
      calc ∑ p : Fin k, v l p ^ 2
          ≤ ∑ p : Fin k, (∑ j : Fin k, W.B l p j ^ 2) * (∑ j : Fin k, w j ^ 2) :=
            Finset.sum_le_sum fun p _ =>
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => W.B l p j) w
        _ = (∑ p : Fin k, ∑ j : Fin k, W.B l p j ^ 2) * (∑ j : Fin k, w j ^ 2) := by
            rw [← Finset.sum_mul]
        _ ≤ (∑ p : Fin k, ∑ j : Fin k, W.B l p j ^ 2) *
              ((∑ i : Fin k, ∑ j : Fin k, W.B l i j ^ 2) * (∑ i : Fin k, W.q l s y i ^ 2)) :=
            mul_le_mul_of_nonneg_left hw_sq hB_nonneg
        _ = (∑ p : Fin k, ∑ j : Fin k, W.B l p j ^ 2) ^ 2 * (∑ i : Fin k, W.q l s y i ^ 2) := by
            ring
    calc Real.sqrt (∑ p : Fin k, v l p ^ 2)
        ≤ Real.sqrt ((∑ p : Fin k, ∑ j : Fin k, W.B l p j ^ 2) ^ 2 *
            (∑ i : Fin k, W.q l s y i ^ 2)) := Real.sqrt_le_sqrt hv_sq
      _ = (∑ p : Fin k, ∑ j : Fin k, W.B l p j ^ 2) *
            Real.sqrt (∑ i : Fin k, W.q l s y i ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB_nonneg]
      _ ≤ (∑ p : Fin k, ∑ j : Fin k, W.B l p j ^ 2) * (2 * ν.radius) :=
          mul_le_mul_of_nonneg_left (W.q_norm_le l s y) hB_nonneg
      _ = (2 * ν.radius) * ∑ p : Fin k, ∑ j : Fin k, W.B l p j ^ 2 := mul_comm _ _
  calc Real.sqrt (∑ p : Fin k, W.u s y p ^ 2)
      = Real.sqrt (∑ p : Fin k, (∑ l : Fin L, v l p) ^ 2) := by
        congr 1; exact Finset.sum_congr rfl fun p _ => by rw [hu p]
    _ ≤ ∑ l : Fin L, Real.sqrt (∑ p : Fin k, v l p ^ 2) :=
        sqrt_sum_finset_sum_le Finset.univ Finset.univ v
    _ ≤ ∑ l : Fin L, (2 * ν.radius) * ∑ p : Fin k, ∑ j : Fin k, W.B l p j ^ 2 :=
        Finset.sum_le_sum fun l _ => hv_norm l
    _ = (2 * ν.radius) * ∑ l : Fin L, ∑ p : Fin k, ∑ j : Fin k, W.B l p j ^ 2 := by
        rw [← Finset.mul_sum]
    _ = 2 * ν.radius * W.total := by
        rw [total, ← Fin.sum_univ_eq_sum_range (fun l => ∑ p, ∑ j, W.B l p j ^ 2) L]

private lemma sum_B_sq_eq_total :
    ∑ p : Fin k, ∑ α : Fin L × Fin k, W.B α.1 p α.2 ^ 2 = W.total := by
  rw [Finset.sum_comm, Fintype.sum_prod_type, total,
    ← Fin.sum_univ_eq_sum_range (fun l => ∑ i, ∑ j, W.B l i j ^ 2) L]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]

private lemma integrable_norm_S (s : ν.supp) :
    Integrable (fun y => Real.exp (W.J s y) * Real.sqrt (∑ p : Fin k, W.S L y p ^ 2))
      (stdG (Fin L × Fin k)) := by
  have hdom_tame : Tame (fun y : Fin L × Fin k → ℝ => 1 + ∑ p : Fin k, W.S L y p ^ 2) :=
    (reg_const 1).add (Reg.sum Finset.univ fun p _ => by
      have hsq : (fun y => W.S L y p ^ 2) = fun y => W.S L y p * W.S L y p :=
        funext fun y => sq _
      rw [hsq]
      exact (W.S_coord_tame L p).mul (W.S_coord_tame L p))
  have hdom : Integrable (fun y => Real.exp (W.J s y) * (1 + ∑ p : Fin k, W.S L y p ^ 2))
      (stdG (Fin L × Fin k)) := W.chain.integrable_E (fun _ => hdom_tame) s
  have hcont : Continuous (fun y => Real.exp (W.J s y) * Real.sqrt (∑ p : Fin k, W.S L y p ^ 2)) :=
    (Real.continuous_exp.comp (W.chain.mild_J s).1.continuous).mul
      (Real.continuous_sqrt.comp (continuous_finset_sum Finset.univ fun p _ =>
        (W.S_coord_mild L p).1.continuous.pow 2))
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have hu : 0 ≤ ∑ p : Fin k, W.S L y p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnonneg : 0 ≤ Real.exp (W.J s y) * Real.sqrt (∑ p : Fin k, W.S L y p ^ 2) :=
    mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc Real.sqrt (∑ p : Fin k, W.S L y p ^ 2)
      ≤ Real.sqrt ((1 + ∑ p : Fin k, W.S L y p ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt (by
          linarith [sq_nonneg (∑ p : Fin k, W.S L y p ^ 2),
            show (1 + ∑ p : Fin k, W.S L y p ^ 2) ^ 2 =
              1 + 2 * (∑ p : Fin k, W.S L y p ^ 2) + (∑ p : Fin k, W.S L y p ^ 2) ^ 2 by ring])
    _ = 1 + ∑ p : Fin k, W.S L y p ^ 2 := Real.sqrt_sq (by linarith)

private lemma sum_exp_terminal (z : Fin k → ℝ) :
    ∑ t : ν.supp, Real.exp (W.h t + ∑ p : Fin k, (t : Vec k) p * z p - W.F L z) = 1 := by
  let Z : ℝ := ∑ t ∈ ν.supp, Real.exp (W.h t + inner ℝ t (WithLp.toLp 2 z))
  have hZ_pos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) ν.nonempty
  have hFL : W.F L z = Real.log Z := W.last z
  have hexpFL : Real.exp (W.F L z) = Z := by rw [hFL]; exact Real.exp_log hZ_pos
  have hsum : ∑ t : ν.supp, Real.exp (W.h t + ∑ p : Fin k, (t : Vec k) p * z p) = Z := by
    rw [Finset.sum_coe_sort ν.supp (fun t : Vec k => Real.exp (W.h t + ∑ p : Fin k, t p * z p))]
    exact Finset.sum_congr rfl fun t _ => by rw [inner_toLp]
  calc ∑ t : ν.supp, Real.exp (W.h t + ∑ p : Fin k, (t : Vec k) p * z p - W.F L z)
      = ∑ t : ν.supp, Real.exp (W.h t + ∑ p : Fin k, (t : Vec k) p * z p) / Real.exp (W.F L z) :=
        Finset.sum_congr rfl fun t _ => Real.exp_sub _ _
    _ = (∑ t : ν.supp, Real.exp (W.h t + ∑ p : Fin k, (t : Vec k) p * z p)) / Real.exp (W.F L z) := by
        rw [← Finset.sum_div]
    _ = Z / Z := by rw [hsum, hexpFL]
    _ = 1 := div_self hZ_pos.ne'

private lemma exp_J_eq_sum_pi (s : ν.supp) (y : Fin L × Fin k → ℝ) :
    Real.exp (W.J s y) =
      ∑ t : ν.supp, Real.exp (W.J t y) *
        Real.exp (W.h s + ∑ p : Fin k, (s : Vec k) p * W.S L y p - W.F L (W.S L y)) := by
  let rest : ℝ := W.F L (W.S L y) -
    ∑ m ∈ Finset.range L, (W.a (m + 1) - W.a m) * W.F (m + 1) (W.S (m + 1) y) - W.a 0 * W.F 0 0
  have hJ : ∀ t : ν.supp,
      Real.exp (W.J t y) =
        Real.exp (W.h t + ∑ p : Fin k, (t : Vec k) p * W.S L y p - W.F L (W.S L y)) *
          Real.exp rest := by
    intro t
    rw [← Real.exp_add]
    congr 1
    simp only [J, rest]
    ring
  have hsum : ∑ t : ν.supp, Real.exp (W.J t y) = Real.exp rest := by
    calc ∑ t : ν.supp, Real.exp (W.J t y)
        = ∑ t : ν.supp,
            Real.exp (W.h t + ∑ p : Fin k, (t : Vec k) p * W.S L y p - W.F L (W.S L y)) *
              Real.exp rest := Finset.sum_congr rfl fun t _ => hJ t
      _ = (∑ t : ν.supp,
            Real.exp (W.h t + ∑ p : Fin k, (t : Vec k) p * W.S L y p - W.F L (W.S L y))) *
            Real.exp rest := by rw [← Finset.sum_mul]
      _ = 1 * Real.exp rest := by rw [W.sum_exp_terminal (W.S L y)]
      _ = Real.exp rest := one_mul _
  rw [← Finset.sum_mul, hsum, hJ s, mul_comm]

theorem mean_norm_S :
    W.chain.E (fun _ y => Real.sqrt (∑ p, W.S L y p ^ 2)) ≤
      Real.sqrt W.total + 2 * ν.radius * W.total := by
  let normS : Chain.Fn (Fin L × Fin k) ν.supp := fun _ y => Real.sqrt (∑ p : Fin k, W.S L y p ^ 2)
  let Ssq : Chain.Fn (Fin L × Fin k) ν.supp := fun _ y => ∑ p : Fin k, W.S L y p ^ 2
  let m : ℝ := W.chain.E normS
  have hSsq_tame : Chain.TameS Ssq := fun _ =>
    Reg.sum Finset.univ fun p _ => by
      have hsq : (fun y => W.S L y p ^ 2) = fun y => W.S L y p * W.S L y p := funext fun y => sq _
      rw [hsq]
      exact (W.S_coord_tame L p).mul (W.S_coord_tame L p)
  have hnormS_int : ∀ s, Integrable (fun y => Real.exp (W.J s y) * normS s y)
      (stdG (Fin L × Fin k)) := fun s => W.integrable_norm_S s
  have hm_sq : m ^ 2 ≤ W.chain.E Ssq := by
    have hnonneg : 0 ≤ W.chain.E (fun s y => (normS s y - m) ^ 2) :=
      W.E_nonneg fun _ _ => sq_nonneg _
    have hexp : (fun s y => (normS s y - m) ^ 2) =
        fun s y => (Ssq s y - (2 * m) * normS s y) + m ^ 2 := by
      ext s y
      have hsq : normS s y ^ 2 = Ssq s y :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [sub_sq, hsq]
      ring
    rw [hexp] at hnonneg
    have h1 : ∀ s, Integrable (fun y => Real.exp (W.J s y) * Ssq s y) (stdG (Fin L × Fin k)) :=
      W.chain.integrable_E hSsq_tame
    have h2 : ∀ s, Integrable (fun y => Real.exp (W.J s y) * ((2 * m) * normS s y))
        (stdG (Fin L × Fin k)) := fun s => by
      have hrew : (fun y => Real.exp (W.J s y) * ((2 * m) * normS s y)) =
          fun y => (2 * m) * (Real.exp (W.J s y) * normS s y) := funext fun y => by ring
      rw [hrew]
      exact (hnormS_int s).const_mul (2 * m)
    have h3 : ∀ s, Integrable (fun y => Real.exp (W.J s y) * m ^ 2) (stdG (Fin L × Fin k)) :=
      W.chain.integrable_E (fun _ => reg_const (m ^ 2))
    have h12 : ∀ s, Integrable (fun y => Real.exp (W.J s y) * (Ssq s y - (2 * m) * normS s y))
        (stdG (Fin L × Fin k)) := fun s => by
      have hrew : (fun y => Real.exp (W.J s y) * (Ssq s y - (2 * m) * normS s y)) =
          fun y => Real.exp (W.J s y) * Ssq s y - Real.exp (W.J s y) * ((2 * m) * normS s y) :=
        funext fun y => mul_sub _ _ _
      rw [hrew]
      exact (h1 s).sub (h2 s)
    rw [W.E_add h12 h3, W.E_sub h1 h2, W.E_const_mul (2 * m) normS, W.E_const] at hnonneg
    change 0 ≤ W.chain.E Ssq - (2 * m) * m + m ^ 2 at hnonneg
    linarith [show (2 * m) * m = 2 * m ^ 2 by ring]
  have hSsq_eq : W.chain.E Ssq =
      W.total + W.chain.E (fun s y => ∑ p : Fin k, W.S L y p * W.u s y p) := by
    have hSsq_rew : Ssq = fun _ y =>
        ∑ p : Fin k, ∑ α : Fin L × Fin k, W.B α.1 p α.2 * (y α * W.S L y p) := by
      ext _ y
      simp only [Ssq]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [sq, W.S_L_apply y p, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [hSsq_rew, W.E_finset_sum Finset.univ
      (fun p _ y => ∑ α : Fin L × Fin k, W.B α.1 p α.2 * (y α * W.S L y p))
      (fun p _ _ => Reg.sum Finset.univ fun α _ =>
        ((reg_coord (Finset.mem_univ α)).mul (W.S_coord_tame L p)).const_mul _)]
    have hterm : ∀ p : Fin k,
        W.chain.E (fun _ y => ∑ α : Fin L × Fin k, W.B α.1 p α.2 * (y α * W.S L y p)) =
        (∑ α : Fin L × Fin k, W.B α.1 p α.2 ^ 2) +
          W.chain.E (fun s y => W.S L y p * W.u s y p) := by
      intro p
      rw [W.E_finset_sum Finset.univ
        (fun α _ y => W.B α.1 p α.2 * (y α * W.S L y p))
        (fun α _ _ => ((reg_coord (Finset.mem_univ α)).mul (W.S_coord_tame L p)).const_mul _)]
      have hstep : ∀ α : Fin L × Fin k,
          W.chain.E (fun _ y => W.B α.1 p α.2 * (y α * W.S L y p)) =
          W.B α.1 p α.2 ^ 2 +
            W.chain.E (fun s y => W.B α.1 p α.2 * (W.S L y p * W.chain.p α s y)) := by
        intro α
        rw [W.E_const_mul, W.E_ibp (fun _ => W.S_coord_tame L p) α]
        have hpd : (fun s y => pd α (fun y => W.S L y p) y + W.S L y p * W.chain.p α s y) =
            fun s y => W.B α.1 p α.2 + W.S L y p * W.chain.p α s y := by
          ext s y; rw [W.pd_S_L α p y]
        rw [hpd, W.E_add (W.chain.integrable_E fun _ => reg_const _)
            (W.chain.integrable_E fun s => (W.S_coord_tame L p).mul (W.chain.tame_p α s)),
          W.E_const, mul_add, ← sq, ← W.E_const_mul]
      simp_rw [hstep, Finset.sum_add_distrib]
      congr 1
      calc ∑ α : Fin L × Fin k, W.chain.E (fun s y => W.B α.1 p α.2 * (W.S L y p * W.chain.p α s y))
          = W.chain.E (fun s y => ∑ α : Fin L × Fin k,
              W.B α.1 p α.2 * (W.S L y p * W.chain.p α s y)) :=
            (W.E_finset_sum Finset.univ
              (fun α s y => W.B α.1 p α.2 * (W.S L y p * W.chain.p α s y))
              (fun α _ s => ((W.S_coord_tame L p).mul (W.chain.tame_p α s)).const_mul _)).symm
        _ = W.chain.E (fun s y => W.S L y p * W.u s y p) := by
            congr 1; ext s y
            simp only [u, Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ => by ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [W.sum_B_sq_eq_total]
    congr 1
    exact (W.E_finset_sum Finset.univ (fun p s y => W.S L y p * W.u s y p)
      (fun p _ s => (W.S_coord_tame L p).mul (W.u_tame p s))).symm
  have hSu_le : W.chain.E (fun s y => ∑ p : Fin k, W.S L y p * W.u s y p) ≤
      (2 * ν.radius * W.total) * m := by
    rw [← W.E_const_mul]
    refine W.E_mono
      (W.chain.integrable_E fun s => Reg.sum Finset.univ fun p _ =>
        (W.S_coord_tame L p).mul (W.u_tame p s))
      (fun s => by
        have hrew : (fun y => Real.exp (W.J s y) * ((2 * ν.radius * W.total) * normS s y)) =
            fun y => (2 * ν.radius * W.total) * (Real.exp (W.J s y) * normS s y) :=
          funext fun y => by ring
        rw [hrew]
        exact (hnormS_int s).const_mul _)
      (fun s y => by
        calc ∑ p : Fin k, W.S L y p * W.u s y p
            ≤ |∑ p : Fin k, W.S L y p * W.u s y p| := le_abs_self _
          _ ≤ Real.sqrt (∑ p : Fin k, W.S L y p ^ 2) * Real.sqrt (∑ p : Fin k, W.u s y p ^ 2) :=
              abs_sum_mul_le Finset.univ _ _
          _ ≤ Real.sqrt (∑ p : Fin k, W.S L y p ^ 2) * (2 * ν.radius * W.total) :=
              mul_le_mul_of_nonneg_left (W.u_norm_le s y) (Real.sqrt_nonneg _)
          _ = (2 * ν.radius * W.total) * normS s y := mul_comm _ _)
  have hR : 0 ≤ ν.radius := radius_nonneg ν
  have hB : 0 ≤ W.total := W.total_nonneg
  have hquad : (m - ν.radius * W.total) ^ 2 ≤ (Real.sqrt W.total + ν.radius * W.total) ^ 2 := by
    have h1 : m ^ 2 ≤ W.total + (2 * ν.radius * W.total) * m := by linarith
    have h2 : Real.sqrt W.total ^ 2 = W.total := Real.sq_sqrt hB
    have h3 : 0 ≤ Real.sqrt W.total * (ν.radius * W.total) :=
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hR hB)
    rw [sub_sq, add_sq, h2]
    linarith [show 2 * m * (ν.radius * W.total) = (2 * ν.radius * W.total) * m by ring,
      show 2 * Real.sqrt W.total * (ν.radius * W.total) =
        2 * (Real.sqrt W.total * (ν.radius * W.total)) by ring]
  have hsqrt : Real.sqrt ((m - ν.radius * W.total) ^ 2) ≤
      Real.sqrt ((Real.sqrt W.total + ν.radius * W.total) ^ 2) :=
    Real.sqrt_le_sqrt hquad
  rw [Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hR hB))] at hsqrt
  change m ≤ Real.sqrt W.total + 2 * ν.radius * W.total
  linarith [le_abs_self (m - ν.radius * W.total),
    show 2 * ν.radius * W.total = ν.radius * W.total + ν.radius * W.total by ring]

/-- The mean of the position on the event that the spin is `s`, in any direction `e`. -/
theorem mean_S_spin (s : ν.supp) (e : Fin k → ℝ) :
    |W.chain.E (fun t y => if t = s then ∑ p, e p * W.S L y p else 0)| ≤
      2 * ν.radius * W.total * Real.sqrt (∑ p, e p ^ 2) *
        W.chain.E (fun t _ => if t = s then 1 else 0) := by
  let ind : Chain.Fn (Fin L × Fin k) ν.supp := fun t _ => if t = s then 1 else 0
  have hind_tame : Chain.TameS ind := fun t => reg_const _
  have hind_nonneg : ∀ t y, 0 ≤ ind t y := fun t _ => by
    simp only [ind]; split_ifs <;> norm_num
  have hEq : W.chain.E (fun t y => if t = s then ∑ p, e p * W.S L y p else 0) =
      W.chain.E (fun t y => ind t y * ∑ p : Fin k, e p * W.u t y p) := by
    have h1 : (fun t y => if t = s then ∑ p : Fin k, e p * W.S L y p else 0) =
        fun t y => ∑ p : Fin k, ∑ α : Fin L × Fin k, (e p * W.B α.1 p α.2) * (y α * ind t y) := by
      ext t y
      simp only [ind]
      split_ifs with hts
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [W.S_L_apply y p, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
      · simp
    rw [h1, W.E_finset_sum Finset.univ
      (fun p t y => ∑ α : Fin L × Fin k, (e p * W.B α.1 p α.2) * (y α * ind t y))
      (fun p _ t => Reg.sum Finset.univ fun α _ =>
        ((reg_coord (Finset.mem_univ α)).mul (hind_tame t)).const_mul _)]
    have hterm : ∀ p : Fin k,
        W.chain.E (fun t y => ∑ α : Fin L × Fin k, (e p * W.B α.1 p α.2) * (y α * ind t y)) =
        W.chain.E (fun t y => ind t y * (e p * W.u t y p)) := by
      intro p
      rw [W.E_finset_sum Finset.univ
        (fun α t y => (e p * W.B α.1 p α.2) * (y α * ind t y))
        (fun α _ t => ((reg_coord (Finset.mem_univ α)).mul (hind_tame t)).const_mul _)]
      have hstep : ∀ α : Fin L × Fin k,
          W.chain.E (fun t y => (e p * W.B α.1 p α.2) * (y α * ind t y)) =
          W.chain.E (fun t y => (e p * W.B α.1 p α.2) * (ind t y * W.chain.p α t y)) := by
        intro α
        rw [W.E_const_mul, W.E_ibp hind_tame α, ← W.E_const_mul]
        congr 1; ext t y
        simp only [ind, pd_const, zero_add]
      simp_rw [hstep]
      calc ∑ α : Fin L × Fin k,
            W.chain.E (fun t y => (e p * W.B α.1 p α.2) * (ind t y * W.chain.p α t y))
          = W.chain.E (fun t y => ∑ α : Fin L × Fin k,
              (e p * W.B α.1 p α.2) * (ind t y * W.chain.p α t y)) :=
            (W.E_finset_sum Finset.univ
              (fun α t y => (e p * W.B α.1 p α.2) * (ind t y * W.chain.p α t y))
              (fun α _ t => ((hind_tame t).mul (W.chain.tame_p α t)).const_mul _)).symm
        _ = W.chain.E (fun t y => ind t y * (e p * W.u t y p)) := by
            congr 1; ext t y
            simp only [u, Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ => by ring
    simp_rw [hterm]
    calc ∑ p : Fin k, W.chain.E (fun t y => ind t y * (e p * W.u t y p))
        = W.chain.E (fun t y => ∑ p : Fin k, ind t y * (e p * W.u t y p)) :=
          (W.E_finset_sum Finset.univ (fun p t y => ind t y * (e p * W.u t y p))
            (fun p _ t => (hind_tame t).mul ((W.u_tame p t).const_mul (e p)))).symm
      _ = W.chain.E (fun t y => ind t y * ∑ p : Fin k, e p * W.u t y p) := by
          congr 1; ext t y
          rw [Finset.mul_sum]
  rw [hEq]
  set C : ℝ := 2 * ν.radius * W.total * Real.sqrt (∑ p : Fin k, e p ^ 2)
  have hbound : ∀ t y, |ind t y * ∑ p : Fin k, e p * W.u t y p| ≤ C * ind t y := by
    intro t y
    rw [abs_mul, abs_of_nonneg (hind_nonneg t y)]
    calc ind t y * |∑ p : Fin k, e p * W.u t y p|
        ≤ ind t y * (Real.sqrt (∑ p : Fin k, e p ^ 2) * Real.sqrt (∑ p : Fin k, W.u t y p ^ 2)) :=
          mul_le_mul_of_nonneg_left (abs_sum_mul_le Finset.univ _ _) (hind_nonneg t y)
      _ ≤ ind t y * (Real.sqrt (∑ p : Fin k, e p ^ 2) * (2 * ν.radius * W.total)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (W.u_norm_le t y) (Real.sqrt_nonneg _)) (hind_nonneg t y)
      _ = C * ind t y := by ring
  have hEu_tame : Chain.TameS (fun t y => ind t y * ∑ p : Fin k, e p * W.u t y p) :=
    fun t => (hind_tame t).mul (Reg.sum Finset.univ fun p _ => (W.u_tame p t).const_mul (e p))
  rw [abs_le]
  constructor
  · have hle : W.chain.E (fun t y => (-C) * ind t y) ≤
        W.chain.E (fun t y => ind t y * ∑ p : Fin k, e p * W.u t y p) :=
      W.E_mono (W.chain.integrable_E fun t => (hind_tame t).const_mul (-C))
        (W.chain.integrable_E hEu_tame) fun t y => by
          rw [neg_mul]
          exact (abs_le.mp (hbound t y)).1
    rw [W.E_const_mul] at hle
    simpa [neg_mul] using hle
  · have hle : W.chain.E (fun t y => ind t y * ∑ p : Fin k, e p * W.u t y p) ≤
        W.chain.E (fun t y => C * ind t y) :=
      W.E_mono (W.chain.integrable_E hEu_tame)
        (W.chain.integrable_E fun t => (hind_tame t).const_mul C) fun t y =>
          (abs_le.mp (hbound t y)).2
    rwa [W.E_const_mul] at hle

theorem prob_ge (hν : W.SpinLaw) (s : ν.supp) (x : Fin k → ℝ) :
    Real.exp (-(4 * ν.radius ^ 2 * W.total) - 2 * ν.radius * Real.sqrt (∑ p, x p ^ 2)) *
      ν.weight s ≤ Real.exp (W.h s + ∑ p, (s : Vec k) p * x p - W.F L x) := by
  let l : (Fin k → ℝ) → ℝ := fun z => W.h s + ∑ p : Fin k, (s : Vec k) p * z p - W.F L z
  let π : (Fin k → ℝ) → ℝ := fun z => Real.exp (l z)
  let n : ℝ := ν.weight s
  have hn_pos : 0 < n := ν.pos s.1 s.2
  have hn_eq : W.chain.E (fun t _ => if t = s then 1 else 0) = n := hν s
  have hl_mild : Mild (∅ : Finset (Fin k)) l := by
    have hrew : l = fun z => (W.h s + ∑ p : Fin k, (s : Vec k) p * z p) + (-1 : ℝ) * W.F L z := by
      ext z; simp only [l]; ring
    rw [hrew]
    exact ((mild_const (W.h s)).add
      (Mild.sum Finset.univ fun p _ => (mild_coord p).const_mul ((s : Vec k) p))).add
      ((W.bound L le_rfl).mild.const_mul (-1 : ℝ))
  have hlS_mild : Mild (∅ : Finset (Fin L × Fin k)) (fun y => l (W.S L y)) :=
    hl_mild.comp fun p => W.S_coord_mild L p
  have hlS_tame : Tame (fun y => l (W.S L y)) := hlS_mild.tame
  have hπS_tame : Tame (fun y => π (W.S L y)) := hlS_mild.exp_tame
  have hfact1 : ∀ {φ : (Fin k → ℝ) → ℝ}, Tame (fun y => φ (W.S L y)) →
      W.chain.E (fun t y => if t = s then φ (W.S L y) else 0) =
        W.chain.E (fun _ y => π (W.S L y) * φ (W.S L y)) := by
    intro φ hφ
    rw [W.E_ite_eq s (fun y => φ (W.S L y))]
    have hrew : (fun y => Real.exp (W.J s y) * φ (W.S L y)) =
        fun y => ∑ t : ν.supp, Real.exp (W.J t y) * (π (W.S L y) * φ (W.S L y)) := by
      ext y
      rw [W.exp_J_eq_sum_pi s y, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hrew]
    exact integral_finset_sum Finset.univ fun t _ =>
      W.chain.integrable_E (fun _ => hπS_tame.mul hφ) t
  have hE_pi : W.chain.E (fun _ y => π (W.S L y)) = n := by
    have h1 := hfact1 (φ := fun _ => 1) (reg_const 1)
    simp only [mul_one] at h1
    rw [← h1, hn_eq]
  have hfact2 : n * Real.log n ≤ W.chain.E (fun t y => if t = s then l (W.S L y) else 0) := by
    rw [hfact1 hlS_tame]
    have hle : W.chain.E (fun _ y => (Real.log n + 1) * π (W.S L y) - n) ≤
        W.chain.E (fun _ y => π (W.S L y) * l (W.S L y)) :=
      W.E_mono
        (W.chain.integrable_E fun _ => (hπS_tame.const_mul (Real.log n + 1)).sub (reg_const n))
        (W.chain.integrable_E fun _ => hπS_tame.mul hlS_tame)
        fun _ y => by
          have htan := mul_log_ge_tangent (Real.exp_pos (l (W.S L y))) hn_pos
          rw [Real.log_exp] at htan
          change (Real.log n + 1) * Real.exp (l (W.S L y)) - n ≤
            Real.exp (l (W.S L y)) * l (W.S L y)
          linarith [show (Real.log n + 1) * Real.exp (l (W.S L y)) - n =
            Real.exp (l (W.S L y)) * Real.log n + Real.exp (l (W.S L y)) - n by ring]
    rw [W.E_sub (W.chain.integrable_E fun _ => hπS_tame.const_mul (Real.log n + 1))
        (W.chain.integrable_E fun _ => reg_const n),
      W.E_const_mul, hE_pi, W.E_const] at hle
    linarith [show (Real.log n + 1) * n - n = n * Real.log n by ring]
  let e : Fin k → ℝ := fun p => (s : Vec k) p - pd p (W.F L) x
  have hconc : ∀ z : Fin k → ℝ, l z ≤ (l x - ∑ p : Fin k, e p * x p) + ∑ p : Fin k, e p * z p := by
    intro z
    have hcvx := hessBound_convex (W.bound L le_rfl) x z
    have hlin : ∑ p : Fin k, e p * z p - ∑ p : Fin k, e p * x p =
        (∑ p : Fin k, (s : Vec k) p * z p - ∑ p : Fin k, (s : Vec k) p * x p) -
          ∑ p : Fin k, pd p (W.F L) x * (z p - x p) := by
      simp only [e, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [l]
    linarith
  have hupper : W.chain.E (fun t y => if t = s then l (W.S L y) else 0) ≤
      (l x - ∑ p : Fin k, e p * x p) * n +
        W.chain.E (fun t y => if t = s then ∑ p : Fin k, e p * W.S L y p else 0) := by
    let c₀ : ℝ := l x - ∑ p : Fin k, e p * x p
    have hT1 : Chain.TameS (fun t y => if t = s then l (W.S L y) else 0) := fun t => by
      by_cases hts : t = s
      · simpa [hts] using hlS_tame
      · simpa [hts] using (reg_const (0 : ℝ) : Tame (fun _ : Fin L × Fin k → ℝ => (0 : ℝ)))
    have hT2 : Chain.TameS (fun t y => if t = s then ∑ p : Fin k, e p * W.S L y p else 0) :=
      fun t => by
        by_cases hts : t = s
        · simpa [hts] using Reg.sum Finset.univ fun p _ => (W.S_coord_tame L p).const_mul (e p)
        · simpa [hts] using (reg_const (0 : ℝ) : Tame (fun _ : Fin L × Fin k → ℝ => (0 : ℝ)))
    have hT0 : Chain.TameS (fun (t : ν.supp) (_ : Fin L × Fin k → ℝ) => c₀ * if t = s then 1 else 0) :=
      fun t => reg_const _
    have hmono := W.E_mono (W.chain.integrable_E hT1)
      (W.chain.integrable_E fun t => (hT0 t).add (hT2 t)) fun t y => by
        by_cases hts : t = s
        · simp only [hts, ↓reduceIte, mul_one, c₀]
          exact hconc (W.S L y)
        · simp [hts]
    rw [W.E_add (W.chain.integrable_E hT0) (W.chain.integrable_E hT2),
      W.E_const_mul c₀, hn_eq] at hmono
    exact hmono
  have he_norm : Real.sqrt (∑ p : Fin k, e p ^ 2) ≤ 2 * ν.radius := by
    have hrew : (∑ p : Fin k, e p ^ 2) = ∑ p : Fin k, ((s : Vec k) p + (-pd p (W.F L) x)) ^ 2 :=
      Finset.sum_congr rfl fun p _ => by simp only [e]; ring
    rw [hrew]
    have h1 := sqrt_sum_add_le Finset.univ (fun p => (s : Vec k) p) (fun p => -pd p (W.F L) x)
    have h2 : Real.sqrt (∑ p : Fin k, (s : Vec k) p ^ 2) ≤ ν.radius := spin_norm_le s
    have h3 : Real.sqrt (∑ p : Fin k, (-pd p (W.F L) x) ^ 2) ≤ ν.radius := by
      simp only [neg_sq]
      exact hessBound_grad_norm_le (W.bound L le_rfl) (radius_nonneg ν) x
    linarith
  have hspin : W.chain.E (fun t y => if t = s then ∑ p : Fin k, e p * W.S L y p else 0) ≤
      4 * ν.radius ^ 2 * W.total * n := by
    have h1 := (le_abs_self _).trans (W.mean_S_spin s e)
    rw [hn_eq] at h1
    have h2 : 2 * ν.radius * W.total * Real.sqrt (∑ p : Fin k, e p ^ 2) * n ≤
        2 * ν.radius * W.total * (2 * ν.radius) * n := by
      have hfac : 0 ≤ 2 * ν.radius * W.total :=
        mul_nonneg (mul_nonneg (by norm_num) (radius_nonneg ν)) W.total_nonneg
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_norm hfac) hn_pos.le
    linarith [show 2 * ν.radius * W.total * (2 * ν.radius) * n =
      4 * ν.radius ^ 2 * W.total * n by ring]
  have hex : -(∑ p : Fin k, e p * x p) ≤ 2 * ν.radius * Real.sqrt (∑ p : Fin k, x p ^ 2) := by
    calc -(∑ p : Fin k, e p * x p)
        ≤ |∑ p : Fin k, e p * x p| := neg_le_abs _
      _ ≤ Real.sqrt (∑ p : Fin k, e p ^ 2) * Real.sqrt (∑ p : Fin k, x p ^ 2) :=
          abs_sum_mul_le Finset.univ e x
      _ ≤ 2 * ν.radius * Real.sqrt (∑ p : Fin k, x p ^ 2) :=
          mul_le_mul_of_nonneg_right he_norm (Real.sqrt_nonneg _)
  have hlog : Real.log n ≤ l x + 4 * ν.radius ^ 2 * W.total +
      2 * ν.radius * Real.sqrt (∑ p : Fin k, x p ^ 2) := by
    have hmul : n * Real.log n ≤ n * (l x + 4 * ν.radius ^ 2 * W.total +
        2 * ν.radius * Real.sqrt (∑ p : Fin k, x p ^ 2)) := by
      have hex_n : (-(∑ p : Fin k, e p * x p)) * n ≤
          (2 * ν.radius * Real.sqrt (∑ p : Fin k, x p ^ 2)) * n :=
        mul_le_mul_of_nonneg_right hex hn_pos.le
      have hring : (l x - ∑ p : Fin k, e p * x p) * n =
          l x * n + (-(∑ p : Fin k, e p * x p)) * n := by ring
      have hring2 : n * (l x + 4 * ν.radius ^ 2 * W.total +
          2 * ν.radius * Real.sqrt (∑ p : Fin k, x p ^ 2)) =
          l x * n + 4 * ν.radius ^ 2 * W.total * n +
            (2 * ν.radius * Real.sqrt (∑ p : Fin k, x p ^ 2)) * n := by ring
      linarith
    exact le_of_mul_le_mul_left hmul hn_pos
  have hexp_le : Real.exp (-(4 * ν.radius ^ 2 * W.total) -
      2 * ν.radius * Real.sqrt (∑ p : Fin k, x p ^ 2) + Real.log n) ≤ Real.exp (l x) :=
    Real.exp_le_exp.mpr (by linarith)
  rwa [Real.exp_add, Real.exp_log hn_pos] at hexp_le

end SpinGlass.Tower
