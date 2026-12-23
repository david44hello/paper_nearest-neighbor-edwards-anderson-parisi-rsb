-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffObj

/-! Continuity of the free energy in the covariances, and existence of a minimum. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff

/-- The sum of the absolute values of the entries. -/
private def size {k : ℕ} (A : Mat k) : ℝ := ∑ i, ∑ j, |A i j|

private lemma size_nonneg {k : ℕ} (A : Mat k) : 0 ≤ size A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma add_size_psd {k : ℕ} {A : Mat k} (hA : A.IsHermitian) :
    (A + size A • (1 : Mat k)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))) fun x => ?_
  have h1 : star x ⬝ᵥ (A + size A • (1 : Mat k)).mulVec x =
      (∑ i, ∑ j, A i j * (x i * x j)) + size A * ∑ i, x i ^ 2 := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    congr 1
    · simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · congr 1
      simp only [dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∀ i j, -(|A i j| * ∑ l, x l ^ 2) ≤ A i j * (x i * x j) := fun i j => by
    have a0 : ∀ i, x i ^ 2 ≤ ∑ l, x l ^ 2 := fun i =>
      Finset.single_le_sum (f := fun l => x l ^ 2) (fun l _ => sq_nonneg (x l)) (Finset.mem_univ i)
    have a1 := a0 i
    have a2 := a0 j
    have a3 : |x i * x j| ≤ ∑ l, x l ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x i - x j), sq_nonneg (x i + x j)]
    have a4 := neg_abs_le (A i j * (x i * x j))
    rw [abs_mul] at a4
    have a5 := mul_le_mul_of_nonneg_left a3 (abs_nonneg (A i j))
    linarith
  have h3 : -(size A * ∑ l, x l ^ 2) ≤ ∑ i, ∑ j, A i j * (x i * x j) := by
    rw [size, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => h2 i j
  rw [h1]
  linarith

/-- Two nonnegative families with a small difference have almost the same free energy. -/
private lemma Phi_near (c : FiniteLevels) {k : ℕ} [NeZero k] {Q R : ℕ → Mat k}
    (hQ : ∀ m, (Q m).PosSemidef) (hR : ∀ m, (R m).PosSemidef) :
    |Phi c Q - Phi c R| ≤ ∑ m ∈ Finset.range c.r, 2 * size (R m - Q m) := by
  set E : ℕ → Mat k := fun m => R m - Q m
  set e : ℝ := ∑ m ∈ Finset.range c.r, size (E m)
  have he : 0 ≤ e := Finset.sum_nonneg fun m _ => size_nonneg _
  have hE : ∀ m, (E m).IsHermitian := fun m => (hR m).1.sub (hQ m).1
  have h1 : ∀ m, (size (E m) • (1 : Mat k)).PosSemidef := fun m =>
    Matrix.PosSemidef.one.smul (size_nonneg _)
  have h2 : ∀ m, (E m + size (E m) • (1 : Mat k)).PosSemidef := fun m => add_size_psd (hE m)
  have hdiag : ∀ m i, E m i i ≤ size (E m) := fun m i => by
    have a1 := Finset.single_le_sum (f := fun j => |E m i j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
    have a2 := Finset.single_le_sum (f := fun i => ∑ j, |E m i j|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (E m i j)) (Finset.mem_univ i)
    exact (le_abs_self _).trans (a1.trans a2)
  have v1 : ∀ i, tot (fun m => size (E m) • (1 : Mat k)) c.r i i ≤ e := fun i => by
    simp [tot, Matrix.sum_apply, e]
  have v2 : ∀ i, tot (fun m => E m + size (E m) • (1 : Mat k)) c.r i i ≤ 2 * e := fun i => by
    simp only [tot, Matrix.sum_apply, e, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith [hdiag m i]
  have p1 := Phi_compare c hR h1 v1
  have p2 := Phi_compare c hQ h2 v2
  have hsame : (fun m => Q m + (E m + size (E m) • (1 : Mat k))) =
      fun m => R m + size (E m) • (1 : Mat k) := by
    funext m
    simp only [E]
    abel
  rw [hsame] at p2
  rw [← Finset.mul_sum]
  change _ ≤ 2 * e
  rw [abs_le]
  constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]

theorem Phi_continuous (c : FiniteLevels) {k : ℕ} [NeZero k] {X : Type} [TopologicalSpace X]
    {Q : X → ℕ → Mat k} (hQ : ∀ x m, (Q x m).PosSemidef) (h : ∀ m, Continuous fun x => Q x m) :
    Continuous fun x => Phi c (Q x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hent : ∀ m i j, Continuous fun x => Q x m i j := fun m i j =>
    (continuous_apply_apply i j).comp (h m)
  have hc : Continuous fun x => ∑ m ∈ Finset.range c.r, 2 * size (Q x₀ m - Q x m) := by
    refine continuous_finset_sum _ fun m _ => continuous_const.mul ?_
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
    exact (continuous_const.sub (hent m i j)).abs
  have h0 : ∑ m ∈ Finset.range c.r, 2 * size (Q x₀ m - Q x₀ m) = 0 := by simp [size]
  have ht := hc.tendsto x₀
  rw [h0] at ht
  exact squeeze_zero (fun x => norm_nonneg _) (fun x => Phi_near c (hQ x) (hQ x₀)) ht

/-! ### The minimum -/

private lemma objective_continuous (N : Network) (c : FiniteLevels) {k : ℕ} [NeZero k] (β : ℝ)
    (v : Fin k → Site N → Vec 2) {δ : Site N → Fin 4 × ℕ × ℕ → ℕ → Mat k} (hδ : Perturb N c v δ)
    (T : Finset (Site N)) (d : ℕ) (p : Site N → ℕ → Mat 2) (τ s : ℝ) {X : Type}
    [TopologicalSpace X] {t : X → ℝ} {u : X → Site N → ℕ → Mat 2}
    {Y : X → Site N → Fin 4 × ℕ × ℕ → ℝ} (ht : Continuous t)
    (hu : ∀ y m a b, Continuous fun z => u z y m a b) (hY : ∀ x e, Continuous fun z => Y z x e)
    (h0 : ∀ z, 0 ≤ t z) (hs : ∀ z, ∃ B, ∀ x, Steps c.r B (u z x)) :
    Continuous fun z => objective N c β v δ T d p τ s (t z) (u z) (Y z) := by
  have hact : ∀ x m a b, Continuous fun z => actS N (u z) x m a b := fun x m a b => by
    simp only [actS, actM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_finset_sum _ fun y _ => continuous_const.mul (hu y m a b)
  have hQ : ∀ m, Continuous fun z => fullQ N β v δ T d (t z) (u z) (Y z) m := fun m => by
    refine continuous_matrix fun i j => ?_
    simp only [fullQ, netQ, siteKer, dotM, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.sub_apply, smul_eq_mul]
    refine ((?_ : Continuous _).add (continuous_const.mul (continuous_finset_sum _ fun x _ =>
      continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ =>
        ((hact x (m + 1) a b).sub (hact x m a b)).mul continuous_const))).add
      (continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun e _ =>
        ((hY x e).pow 2).mul continuous_const)
    split_ifs
    · simp only [Matrix.smul_apply, smul_eq_mul]
      exact ht.mul continuous_const
    · exact continuous_const
  have hpsd : ∀ z m, (fullQ N β v δ T d (t z) (u z) (Y z) m).PosSemidef := fun z m => by
    obtain ⟨B, hB⟩ := hs z
    exact (netQ_psd N β v (h0 z) hB m).add (Matrix.posSemidef_sum _ fun x _ =>
      Matrix.posSemidef_sum _ fun e _ => (hδ.psd x e m).smul (sq_nonneg _))
  have hform : Continuous fun z => stepForm N c p (u z) := by
    simp only [stepForm, avg, stepPair, dotM]
    exact (continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun j _ =>
      continuous_const.mul (continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ =>
        continuous_const.mul (hact x j a b))).div_const _
  unfold objective
  refine (((Phi_continuous c hpsd hQ).neg.add (continuous_const.mul (continuous_finset_sum _
    fun x _ => continuous_finset_sum _ fun e _ => ((hY x e).sub continuous_const).pow 2))).sub
    (continuous_const.mul hform)).sub ((ht.mul continuous_const).mul continuous_const)

private lemma step_psd {r : ℕ} {B : ℝ} {u : ℕ → Mat 2} (h : Steps r B u) (m : ℕ) :
    (u m).PosSemidef ∧ (B • (1 : Mat 2) - u m).PosSemidef := by
  have up : ∀ n m, (u (m + n) - u m).PosSemidef := by
    intro n m
    induction n with
    | zero => simpa using Matrix.PosSemidef.zero
    | succ n ih =>
      have := (h.inc (m + n)).add ih
      rwa [sub_add_sub_cancel] at this
  constructor
  · have := up m 0
    rwa [zero_add, h.zero, sub_zero] at this
  · rcases le_total m r with hm | hm
    · have h1 := up (r - m) m
      rw [Nat.add_sub_cancel' hm] at h1
      have := h.top.add h1
      rwa [sub_add_sub_cancel] at this
    · rw [h.rest m hm]
      exact h.top

private lemma entry_bound {A : Mat 2} {B : ℝ} (h0 : A.PosSemidef)
    (h1 : (B • (1 : Mat 2) - A).PosSemidef) (i j : Fin 2) : A i j ∈ Set.Icc (-B) B := by
  have hs : A 1 0 = A 0 1 := by simpa using congrFun (congrFun h0.1 0) 1
  have a0 := h0.diag_nonneg (i := 0)
  have a1 := h0.diag_nonneg (i := 1)
  have b0 := h1.diag_nonneg (i := 0)
  have b1 := h1.diag_nonneg (i := 1)
  have c1 := h0.dotProduct_mulVec_nonneg ![1, 1]
  have c2 := h0.dotProduct_mulVec_nonneg ![1, -1]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hs] at a0 a1 b0 b1 c1 c2
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Set.mem_Icc] <;>
    constructor <;> linarith

/-- Time, paths and amplitudes. -/
private abbrev Param (N : Network) : Type :=
  ℝ × (Site N → ℕ → Mat 2) × (Site N → Fin 4 × ℕ × ℕ → ℝ)

/-- The admissible points with bounds for all amplitudes. -/
private def paramSet (N : Network) (r : ℕ) (B s : ℝ) : Set (Param N) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ (∀ x, Steps r (B * (1 - z.1)) (z.2.1 x)) ∧
    ∀ x e, z.2.2 x e ∈ Set.Icc (s / 2) (3 * s / 2)}

private lemma param_time (N : Network) : Continuous fun z : Param N => z.1 := continuous_fst

private lemma param_path (N : Network) (x : Site N) (m : ℕ) :
    Continuous fun z : Param N => z.2.1 x m :=
  (continuous_apply m).comp ((continuous_apply x).comp (continuous_fst.comp continuous_snd))

private lemma param_amp (N : Network) (x : Site N) (e : Fin 4 × ℕ × ℕ) :
    Continuous fun z : Param N => z.2.2 x e :=
  (continuous_apply e).comp ((continuous_apply x).comp (continuous_snd.comp continuous_snd))

private lemma steps_closed (N : Network) (r : ℕ) (B : ℝ) (x : Site N) :
    IsClosed {z : Param N | Steps r (B * (1 - z.1)) (z.2.1 x)} := by
  have hp : IsClosed {A : Mat 2 | A.PosSemidef} := Matrix.posSemidef_is_closed
  have e : {z : Param N | Steps r (B * (1 - z.1)) (z.2.1 x)} = {z | z.2.1 x 0 = 0} ∩
      ((⋂ m, {z | (z.2.1 x (m + 1) - z.2.1 x m).PosSemidef}) ∩
      ((⋂ m, ⋂ (_ : r ≤ m), {z | z.2.1 x m = z.2.1 x r}) ∩
      {z | ((B * (1 - z.1)) • (1 : Mat 2) - z.2.1 x r).PosSemidef})) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.zero, h.inc, h.rest, h.top⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  rw [e]
  have c1 : IsClosed {z : Param N | z.2.1 x 0 = 0} :=
    isClosed_eq (param_path N x 0) continuous_const
  have c2 : ∀ m, IsClosed {z : Param N | (z.2.1 x (m + 1) - z.2.1 x m).PosSemidef} := fun m =>
    hp.preimage ((param_path N x (m + 1)).sub (param_path N x m))
  have c3 : ∀ m, IsClosed {z : Param N | z.2.1 x m = z.2.1 x r} := fun m =>
    isClosed_eq (param_path N x m) (param_path N x r)
  have c4 : IsClosed {z : Param N | ((B * (1 - z.1)) • (1 : Mat 2) - z.2.1 x r).PosSemidef} := by
    have h : Continuous fun z : Param N => (B * (1 - z.1)) • (1 : Mat 2) - z.2.1 x r :=
      ((continuous_const.mul (continuous_const.sub (param_time N))).smul continuous_const).sub
        (param_path N x r)
    exact hp.preimage h
  exact c1.inter ((isClosed_iInter c2).inter
    ((isClosed_iInter fun m => isClosed_iInter fun _ => c3 m).inter c4))

private lemma paramSet_closed (N : Network) (r : ℕ) (B s : ℝ) : IsClosed (paramSet N r B s) := by
  have e : paramSet N r B s = {z | 0 ≤ z.1} ∩ ({z | z.1 ≤ 1} ∩
      ((⋂ x, {z | Steps r (B * (1 - z.1)) (z.2.1 x)}) ∩
        ⋂ x, ⋂ e, {z | z.2.2 x e ∈ Set.Icc (s / 2) (3 * s / 2)})) := by
    ext z
    simp only [paramSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  have c1 : IsClosed {z : Param N | 0 ≤ z.1} := isClosed_le continuous_const (param_time N)
  have c2 : IsClosed {z : Param N | z.1 ≤ 1} := isClosed_le (param_time N) continuous_const
  have c3 : ∀ x e, IsClosed {z : Param N | z.2.2 x e ∈ Set.Icc (s / 2) (3 * s / 2)} :=
    fun x e => isClosed_Icc.preimage (param_amp N x e)
  exact c1.inter (c2.inter ((isClosed_iInter fun x => steps_closed N r B x).inter
    (isClosed_iInter fun x => isClosed_iInter fun e => c3 x e)))

/-- The matrices with bounded entries. -/
private def matBox (B : ℝ) : Set (Mat 2) := {A | ∀ i j, A i j ∈ Set.Icc (-B) B}

private lemma matBox_compact (B : ℝ) : IsCompact (matBox B) := by
  have h : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have e : matBox B =
      (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => Set.Icc (-B) B) := by
    ext A
    exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
  rw [e]
  exact h

private lemma paramSet_compact (N : Network) (r : ℕ) {B : ℝ} (hB : 0 ≤ B) (s : ℝ) :
    IsCompact (paramSet N r B s) := by
  have h1 : IsCompact (Set.univ.pi fun _ : Site N => Set.univ.pi fun _ : ℕ => matBox B) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => matBox_compact B
  have h2 : IsCompact (Set.univ.pi fun _ : Site N => Set.univ.pi fun _ : Fin 4 × ℕ × ℕ =>
      Set.Icc (s / 2) (3 * s / 2)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (h1.prod h2)).of_isClosed_subset
    (paramSet_closed N r B s) ?_
  rintro ⟨t, u, Y⟩ ⟨a, b, h, y⟩
  simp only at a b h y
  refine ⟨⟨a, b⟩, fun x _ m _ i j => ?_, fun x _ e _ => y x e⟩
  have h2 := step_psd (h x) m
  have h3 := entry_bound h2.1 h2.2 i j
  have h4 : B * (1 - t) ≤ B := by nlinarith
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

private lemma paramSet_nonempty (N : Network) (r : ℕ) (B : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (paramSet N r B s).Nonempty := by
  have hs' : s ∈ Set.Icc (s / 2) (3 * s / 2) := ⟨by linarith, by linarith⟩
  have h0 : Steps r (B * (1 - 1)) fun _ => (0 : Mat 2) := by
    refine ⟨rfl, fun m => ?_, fun _ _ => rfl, ?_⟩
    · rw [sub_zero]; exact Matrix.PosSemidef.zero
    · rw [sub_self, mul_zero, zero_smul, sub_zero]; exact Matrix.PosSemidef.zero
  exact ⟨(1, fun _ _ => 0, fun _ _ => s), zero_le_one, le_rfl, fun _ => h0, fun _ _ => hs'⟩

private lemma best_on (N : Network) (c : FiniteLevels) {k : ℕ} [NeZero k] (β : ℝ)
    (v : Fin k → Site N → Vec 2) {δ : Site N → Fin 4 × ℕ × ℕ → ℕ → Mat k} (hδ : Perturb N c v δ)
    (T : Finset (Site N)) (d : ℕ) (p : Site N → ℕ → Mat 2) {B : ℝ} (hB : 0 ≤ B) (τ : ℝ) {s : ℝ}
    (hs : 0 ≤ s) : ∃ z ∈ paramSet N c.r B s, ∀ z' ∈ paramSet N c.r B s,
      objective N c β v δ T d p τ s z.1 z.2.1 z.2.2 ≤
        objective N c β v δ T d p τ s z'.1 z'.2.1 z'.2.2 := by
  have h1 : Continuous fun z : paramSet N c.r B s =>
      objective N c β v δ T d p τ s z.1.1 z.1.2.1 z.1.2.2 := by
    refine objective_continuous N c β v hδ T d p τ s
      (t := fun z : paramSet N c.r B s => z.1.1) (u := fun z => z.1.2.1) (Y := fun z => z.1.2.2)
      ((param_time N).comp continuous_subtype_val) (fun y m a b => ?_)
      (fun x e => (param_amp N x e).comp continuous_subtype_val) (fun z => z.2.1)
      fun z => ⟨_, z.2.2.2.1⟩
    exact (continuous_apply_apply a b).comp ((param_path N y m).comp continuous_subtype_val)
  have hcont : ContinuousOn (fun z : Param N => objective N c β v δ T d p τ s z.1 z.2.1 z.2.2)
      (paramSet N c.r B s) := continuousOn_iff_continuous_restrict.mpr h1
  obtain ⟨z, hz, hmin⟩ := (paramSet_compact N c.r hB s).exists_isMinOn
    (paramSet_nonempty N c.r B hs) hcont
  exact ⟨z, hz, fun z' hz' => hmin hz'⟩

private lemma extend {A E : Type} (S : A → E → Prop) (Y : A → E → ℝ) (s : ℝ) :
    ∃ Z : A → E → ℝ, (∀ x e, S x e → Z x e = Y x e) ∧ ∀ x e, ¬S x e → Z x e = s := by
  classical
  exact ⟨fun x e => if S x e then Y x e else s, fun x e h => if_pos h, fun x e h => if_neg h⟩

private lemma objective_congr (N : Network) (c : FiniteLevels) {k : ℕ} (β : ℝ)
    (v : Fin k → Site N → Vec 2) (δ : Site N → Fin 4 × ℕ × ℕ → ℕ → Mat k)
    (T : Finset (Site N)) (d : ℕ) (p : Site N → ℕ → Mat 2) (τ s t : ℝ) (u : Site N → ℕ → Mat 2)
    {Y Z : Site N → Fin 4 × ℕ × ℕ → ℝ} (h : ∀ x ∈ T, ∀ e ∈ tests d, Z x e = Y x e) :
    objective N c β v δ T d p τ s t u Z = objective N c β v δ T d p τ s t u Y := by
  have h1 : fullQ N β v δ T d t u Z = fullQ N β v δ T d t u Y := by
    funext m
    unfold fullQ
    congr 1
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun e he => by rw [h x hx e he]
  have h2 : ∑ x ∈ T, ∑ e ∈ tests d, (Z x e - s) ^ 2 = ∑ x ∈ T, ∑ e ∈ tests d, (Y x e - s) ^ 2 :=
    Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun e he => by rw [h x hx e he]
  unfold objective
  rw [h1, h2]

theorem exists_best (N : Network) (c : FiniteLevels) {k : ℕ} [NeZero k] (β : ℝ)
    (v : Fin k → Site N → Vec 2) {δ : Site N → Fin 4 × ℕ × ℕ → ℕ → Mat k} (hδ : Perturb N c v δ)
    (T : Finset (Site N)) (d : ℕ) (p : Site N → ℕ → Mat 2) {B : ℝ} (hB : 0 ≤ B) (τ : ℝ) {s : ℝ}
    (hs : 0 ≤ s) : ∃ t u Y, IsBest N c β v δ T d p B τ s t u Y := by
  obtain ⟨⟨t, u, Y⟩, ⟨h1, h2, h3, h4⟩, hmin⟩ := best_on N c β v hδ T d p hB τ hs
  have hdom : Dom N c T d B s t u Y := ⟨h1, h2, h3, fun x _ e _ => h4 x e⟩
  refine ⟨t, u, Y, ⟨hdom, fun t' u' Y' h => ?_⟩⟩
  have hs' : s ∈ Set.Icc (s / 2) (3 * s / 2) := ⟨by linarith, by linarith⟩
  obtain ⟨Z, hZ, hZ'⟩ := extend (fun (x : Site N) (e : Fin 4 × ℕ × ℕ) => x ∈ T ∧ e ∈ tests d) Y' s
  have hbox : ∀ x e, Z x e ∈ Set.Icc (s / 2) (3 * s / 2) := fun x e => by
    rcases Classical.em (x ∈ T ∧ e ∈ tests d) with hx | hx
    · rw [hZ x e hx]
      exact h.2.2.2 x hx.1 e hx.2
    · rw [hZ' x e hx]
      exact hs'
  have hmem : ((t', u', Z) : Param N) ∈ paramSet N c.r B s := ⟨h.1, h.2.1, h.2.2.1, hbox⟩
  have h5 : objective N c β v δ T d p τ s t u Y ≤ objective N c β v δ T d p τ s t' u' Z :=
    hmin (t', u', Z) hmem
  have h6 : objective N c β v δ T d p τ s t' u' Z = objective N c β v δ T d p τ s t' u' Y' :=
    objective_congr N c β v δ T d p τ s t' u' (Y := Y') (Z := Z)
      fun x hx e he => hZ x e ⟨hx, he⟩
  exact h5.trans_eq h6

end SpinGlass.Aff
