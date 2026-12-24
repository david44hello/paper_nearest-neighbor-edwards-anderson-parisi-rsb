-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffObj
public import SpinGlass.Proofs.HopfMatrix

/-! What holds at a minimum of the objective: the amplitudes are tuned, the comparison with the
end point of the time interval, and the inequality from the variation in time and paths. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace SpinGlass.Aff
variable (N : Network) (c : FiniteLevels) {k : ℕ} [NeZero k] {β : ℝ} {v : Fin k → Site N → Vec 2}
  {δ : Site N → Fin 4 × ℕ × ℕ → ℕ → Mat k} {T : Finset (Site N)} {d : ℕ}
  {p : Site N → ℕ → Mat 2} {P B τ s t : ℝ} {u : Site N → ℕ → Mat 2}
  {Y : Site N → Fin 4 × ℕ × ℕ → ℝ}

/-! ### Linearity -/

private lemma dotM_sum_right_bst {ι : Type} (t : Finset ι) (A : Mat 2) (f : ι → Mat 2) :
    dotM A (∑ i ∈ t, f i) = ∑ i ∈ t, dotM A (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotM_add_right, ih]

omit [NeZero k] in
private lemma pert_psd (hδ : Perturb N c v δ) (Y : Site N → Fin 4 × ℕ × ℕ → ℝ) (m : ℕ) :
    (∑ x ∈ T, ∑ e ∈ tests d, Y x e ^ 2 • δ x e m).PosSemidef :=
  Matrix.posSemidef_sum _ fun x _ => Matrix.posSemidef_sum _ fun e _ =>
    (hδ.psd x e m).smul (sq_nonneg _)

omit [NeZero k] in
private lemma tot_smul_bst (a : ℝ) (Q : ℕ → Mat k) (j : ℕ) (i i' : Fin k) :
    tot (fun m => a • Q m) j i i' = a * tot Q j i i' := by
  simp [tot, Matrix.sum_apply, Finset.mul_sum]

omit [NeZero k] in
private lemma pert_diag (hδ : Perturb N c v δ) (Y : Site N → Fin 4 × ℕ × ℕ → ℝ) (i : Fin k) :
    tot (fun m => ∑ x ∈ T, ∑ e ∈ tests d, Y x e ^ 2 • δ x e m) c.r i i ≤
      ∑ x ∈ T, ∑ e ∈ tests d, Y x e ^ 2 := by
  have h1 : tot (fun m => ∑ x ∈ T, ∑ e ∈ tests d, Y x e ^ 2 • δ x e m) c.r i i =
      ∑ x ∈ T, ∑ e ∈ tests d, Y x e ^ 2 * tot (δ x e) c.r i i := by
    simp only [tot, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  rw [h1]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ => ?_
  exact mul_le_of_le_one_right (sq_nonneg _) (hδ.diag x e i)

theorem fullQ_psd (hδ : Perturb N c v δ) (h : IsBest N c β v δ T d p B τ s t u Y) (m : ℕ) :
    (fullQ N β v δ T d t u Y m).PosSemidef :=
  (netQ_psd N β v h.1.1 h.1.2.2.1 m).add (pert_psd N c hδ Y m)

open Classical in
/-- The amplitudes with one of them replaced by `z`. -/
private def upd (Y : Site N → Fin 4 × ℕ × ℕ → ℝ) (x : Site N) (e : Fin 4 × ℕ × ℕ) (z : ℝ) :
    Site N → Fin 4 × ℕ × ℕ → ℝ := fun x' e' => if x' = x ∧ e' = e then z else Y x' e'

private lemma upd_sum {M : Type} [AddCommGroup M] (Y : Site N → Fin 4 × ℕ × ℕ → ℝ) {x : Site N}
    (hx : x ∈ T) {e : Fin 4 × ℕ × ℕ} (he : e ∈ tests d) (z : ℝ)
    (f : Site N → Fin 4 × ℕ × ℕ → ℝ → M) :
    ∑ x' ∈ T, ∑ e' ∈ tests d, f x' e' (upd N Y x e z x' e') =
      ∑ x' ∈ T, ∑ e' ∈ tests d, f x' e' (Y x' e') + (f x e z - f x e (Y x e)) := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem x hx fun x' _ hne => Finset.sum_eq_zero fun e' _ => by
    simp [upd, hne], Finset.sum_eq_single_of_mem e he fun e' _ hne => by simp [upd, hne]]
  simp [upd]

omit [NeZero k] in
private lemma fullQ_upd (Y : Site N → Fin 4 × ℕ × ℕ → ℝ) {x : Site N}
    (hx : x ∈ T) {e : Fin 4 × ℕ × ℕ} (he : e ∈ tests d) (z : ℝ) (m : ℕ) :
    fullQ N β v δ T d t u (upd N Y x e z) m =
      fullQ N β v δ T d t u (upd N Y x e 0) m + z ^ 2 • δ x e m := by
  have h1 := upd_sum N Y hx he z fun x' e' y => y ^ 2 • δ x' e' m
  have h2 := upd_sum N Y hx he 0 fun x' e' y => y ^ 2 • δ x' e' m
  simp only [fullQ]
  rw [h1, h2]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul]
  abel

private lemma upd_self (Y : Site N → Fin 4 × ℕ × ℕ → ℝ) (x : Site N) (e : Fin 4 × ℕ × ℕ) :
    upd N Y x e (Y x e) = Y := by
  funext x' e'
  simp only [upd]
  split_ifs with h
  · rw [h.1, h.2]
  · rfl

theorem best_tuned (hδ : Perturb N c v δ) (hs : 4 ≤ s) (h : IsBest N c β v δ T d p B τ s t u Y)
    {x : Site N} (hx : x ∈ T) {g : Fin 4} {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) (hij : 1 ≤ i + j) :
    Tuned c (fullQ N β v δ T d t u Y) (s / 2) fun a b => mono i j (pairOf N c v x g a b) := by
  have he : ((g, i, j) : Fin 4 × ℕ × ℕ) ∈ tests d := by
    simp only [tests, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      true_and]
    omega
  set e : Fin 4 × ℕ × ℕ := (g, i, j) with hedef
  obtain ⟨⟨ht0, ht1, hu, hY⟩, hmin⟩ := h
  set R : ℕ → Mat k := fullQ N β v δ T d t u (upd N Y x e 0) with hR
  have hRp : ∀ m, (R m).PosSemidef := fun m =>
    (netQ_psd N β v ht0 hu m).add (pert_psd N c hδ _ m)
  set y := Y x e with hy
  set φ : ℝ → ℝ := fun z => Phi c fun m => R m + z ^ 2 • δ x e m with hφ
  have hfull : ∀ z, fullQ N β v δ T d t u (upd N Y x e z) = fun m => R m + z ^ 2 • δ x e m :=
    fun z => funext fun m => fullQ_upd N Y hx he z m
  have hY0 : fullQ N β v δ T d t u Y = fun m => R m + y ^ 2 • δ x e m := by
    rw [← hfull, hy, upd_self]
  have hyb := hY x hx e he
  have hstep : ∀ z, s / 2 ≤ z → z ≤ 3 * s / 2 →
      φ z ≤ φ y + 16 * ((z - s) ^ 2 - (y - s) ^ 2) := by
    intro z hz1 hz2
    have hm := hmin t u (upd N Y x e z) ⟨ht0, ht1, hu, fun x' hx' e' he' => by
      simp only [upd]
      split_ifs with hc
      · exact ⟨hz1, hz2⟩
      · exact hY x' hx' e' he'⟩
    simp only [objective, hfull, hY0] at hm
    rw [upd_sum N Y hx he z fun _ _ y => (y - s) ^ 2] at hm
    simp only [hφ]
    linarith
  have hcomp : ∀ z₁ z₂, 0 ≤ z₁ → z₁ ≤ z₂ →
      φ z₁ - (z₂ ^ 2 - z₁ ^ 2) / 2 ≤ φ z₂ ∧ φ z₂ ≤ φ z₁ := by
    intro z₁ z₂ h0 h1
    have hd : 0 ≤ z₂ ^ 2 - z₁ ^ 2 := by nlinarith
    have := Phi_compare c (Q := fun m => R m + z₁ ^ 2 • δ x e m)
      (δ := fun m => (z₂ ^ 2 - z₁ ^ 2) • δ x e m)
      (fun m => (hRp m).add ((hδ.psd x e m).smul (sq_nonneg _)))
      (fun m => (hδ.psd x e m).smul hd) (V := z₂ ^ 2 - z₁ ^ 2) (fun i => by
        rw [tot_smul_bst]
        exact mul_le_of_le_one_right hd (hδ.diag x e i))
    have hE : (fun m => R m + z₁ ^ 2 • δ x e m + (z₂ ^ 2 - z₁ ^ 2) • δ x e m) =
        fun m => R m + z₂ ^ 2 • δ x e m := by
      funext m
      rw [add_assoc, ← add_smul]
      congr 2
      ring
    rw [hE] at this
    exact this
  have hy0 : 0 ≤ y := by linarith [hyb.1]
  have hs0 := hstep s (by linarith) (by linarith)
  have hys : y ≤ s := by
    by_contra hc
    have h1 := (hcomp s y (by linarith) (by linarith)).2
    nlinarith [mul_pos (sub_pos.mpr (not_le.mp hc)) (sub_pos.mpr (not_le.mp hc))]
  have hys2 : 15 * s / 16 ≤ y := by
    have h1 := (hcomp y s hy0 hys).1
    by_contra hc
    nlinarith [not_le.mp hc]
  refine ⟨R, δ x e, y, 32 * (y - s), hRp, hδ.psd x e, hδ.diag x e, ?_, hyb.1, ?_, ?_, ?_⟩
  · exact hδ.cov x e hij
  · intro m
    rw [hY0]
  · rw [hY0]
    have := hstep (y + 1) (by linarith) (by linarith)
    simp only [hφ] at this
    linarith
  · rw [hY0]
    have := hstep (y - 1) (by linarith) (by linarith)
    simp only [hφ] at this
    linarith

/-! ### The form of two step paths -/

private lemma stepForm_eq (p q : Site N → ℕ → Mat 2) : stepForm N c p q =
    (∑ x, ∑ y, ∑ j ∈ Finset.range (c.r + 1),
      N.S x y * (mass c j * dotM (p x j) (q y j))) / N.n := by
  simp only [stepForm, avg, stepPair, actS, actM, dotM_sum_right_bst, dotM_smul_right]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

private lemma stepForm_symm (p q : Site N → ℕ → Mat 2) :
    stepForm N c p q = stepForm N c q p := by
  rw [stepForm_eq, stepForm_eq, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [N.symm, dotM_comm]

private lemma stepForm_add (p q w : Site N → ℕ → Mat 2) (a : ℝ) :
    stepForm N c p (fun x m => q x m + a • w x m) = stepForm N c p q + a * stepForm N c p w := by
  rw [stepForm_eq, stepForm_eq, stepForm_eq, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, dotM_add_right, dotM_smul_right]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma stepForm_zero (p : Site N → ℕ → Mat 2) :
    stepForm N c p (fun _ _ => 0) = 0 := by
  simp [stepForm_eq]

theorem best_value (hδ : Perturb N c v δ) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : IsBest N c β v δ T d p B τ s t u Y) :
    Phi c (netQ N β v 1 fun _ _ => 0) ≤ Phi c (netQ N β v t u) + N.n * stepForm N c p u -
      (1 - t) * N.n * (β ^ 2 / 4 * stepForm N c p p - τ) +
        T.card * (tests d).card * s ^ 2 / 2 := by
  obtain ⟨⟨ht0, ht1, hu, hY⟩, hmin⟩ := h
  have hzero : ∀ x : Site N, Steps c.r (B * (1 - 1)) ((fun _ _ => 0 : Site N → ℕ → Mat 2) x) :=
    fun x => ⟨rfl, fun m => by simpa using Matrix.PosSemidef.zero, fun m _ => rfl, by
      simpa using Matrix.PosSemidef.zero⟩
  have hm := hmin 1 (fun _ _ => 0) (fun _ _ => s) ⟨zero_le_one, le_rfl, hzero,
    fun x _ e _ => ⟨by linarith, by linarith⟩⟩
  have h1 := (Phi_compare c (Q := netQ N β v t u)
    (δ := fun m => ∑ x ∈ T, ∑ e ∈ tests d, Y x e ^ 2 • δ x e m)
    (netQ_psd N β v ht0 hu) (pert_psd N c hδ Y) (pert_diag N c hδ Y)).2
  have h2 := (Phi_compare c (Q := netQ N β v 1 fun _ _ => 0)
    (δ := fun m => ∑ x ∈ T, ∑ e ∈ tests d, s ^ 2 • δ x e m)
    (netQ_psd N β v zero_le_one hzero) (pert_psd N c hδ fun _ _ => s)
    (pert_diag N c hδ fun _ _ => s)).1
  have h3 : (0 : ℝ) ≤ ∑ x ∈ T, ∑ e ∈ tests d, (Y x e - s) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [objective, stepForm_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, mul_zero] at hm
  simp only [Finset.sum_const, nsmul_eq_mul] at h2
  change Phi c (fullQ N β v δ T d t u Y) ≤ _ at h1
  have h4 : (fun m => netQ N β v 1 (fun _ _ => 0) m + ∑ x ∈ T, ∑ e ∈ tests d, s ^ 2 • δ x e m) =
      fullQ N β v δ T d 1 (fun _ _ => 0) (fun _ _ => s) := rfl
  rw [h4] at h2
  nlinarith

/-! ### The variation in time and paths -/

omit [NeZero k] in
private lemma siteKer_add (q w : Site N → Mat 2) (a : ℝ) :
    siteKer N v (fun x => q x + a • w x) = siteKer N v q + a • siteKer N v w := by
  ext i j
  simp only [siteKer, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    dotM_add_left, dotM_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma actS_add (q w : Site N → ℕ → Mat 2) (a : ℝ) (x : Site N) (m : ℕ) :
    actS N (fun x m => q x m + a • w x m) x m = actS N q x m + a • actS N w x m := by
  simp only [actS, actM, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => smul_comm _ _ _

private lemma Steps.widen {r : ℕ} {B B' : ℝ} {q : ℕ → Mat 2} (h : Steps r B q) (hB : B ≤ B') :
    Steps r B' q := by
  refine ⟨h.zero, h.inc, h.rest, ?_⟩
  have := h.top.add ((Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).smul (sub_nonneg.mpr hB))
  convert! this using 1
  rw [sub_smul]
  abel

private lemma triple_meas : Measurable fun a : ℕ → Joint c k =>
    ((c.meet (a 0).1 (a 1).1, (a 0).2, (a 1).2) : Fin (c.r + 1) × Fin k × Fin k) := by
  have h2 : Measurable fun a : ℕ → Joint c k => (a 0, a 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  let F : Joint c k × Joint c k → Fin (c.r + 1) × Fin k × Fin k :=
    fun z => (c.meet z.1.1 z.2.1, z.1.2, z.2.2)
  exact (measurable_of_countable F).comp h2

private lemma triple_int (Q : ℕ → Mat k) (f : ℕ → Fin k → Fin k → ℝ) :
    Integrable (fun a => f (c.meet (a 0).1 (a 1).1) (a 0).2 (a 1).2) (replicaLaw c Q) := by
  have := replicaLaw_prob c Q
  have hp : IsFiniteMeasure ((replicaLaw c Q).map fun a : ℕ → Joint c k =>
    ((c.meet (a 0).1 (a 1).1, (a 0).2, (a 1).2) : Fin (c.r + 1) × Fin k × Fin k)) := inferInstance
  exact (Integrable.of_finite (f := fun z : Fin (c.r + 1) × Fin k × Fin k => f z.1 z.2.1 z.2.2)
    (μ := (replicaLaw c Q).map fun a : ℕ → Joint c k =>
      ((c.meet (a 0).1 (a 1).1, (a 0).2, (a 1).2) : Fin (c.r + 1) × Fin k × Fin k))).comp_measurable
    (triple_meas c)

private lemma mass_pos_bst {j : ℕ} (hj : j ≤ c.r) : 0 < mass c j := by
  unfold mass times
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    have h1 : c.m 0 < c.m ⟨0 + 1, by omega⟩ := c.mono (by simp [Fin.lt_def])
    rw [c.first] at h1
    simpa using h1
  · have h1 : j + 1 < c.r + 2 := by omega
    have h2 : j - 1 + 1 < c.r + 2 := by omega
    rw [dite_eq_left h1, dite_eq_left h2, ite_eq_right h.ne']
    exact sub_pos.mpr (c.mono (by simp only [Fin.lt_def]; omega))

private lemma triple_mean (Q : ℕ → Mat k) (f : ℕ → Fin k → Fin k → ℝ) :
    ∫ a, f (c.meet (a 0).1 (a 1).1) (a 0).2 (a 1).2 ∂replicaLaw c Q =
      ∑ j ∈ Finset.range (c.r + 1), ∑ i, ∑ i', mass c j * pairMass c Q j i i' * f j i i' := by
  have := replicaLaw_prob c Q
  set g : (ℕ → Joint c k) → Fin (c.r + 1) × Fin k × Fin k :=
    fun a => (c.meet (a 0).1 (a 1).1, (a 0).2, (a 1).2) with hg
  have hgm : Measurable g := triple_meas c
  let F : Fin (c.r + 1) × Fin k × Fin k → ℝ := fun z => f z.1 z.2.1 z.2.2
  have hp : IsFiniteMeasure ((replicaLaw c Q).map g) := inferInstance
  have h1 : ∫ a, F (g a) ∂replicaLaw c Q = ∫ z, F z ∂(replicaLaw c Q).map g :=
    (integral_map hgm.aemeasurable (measurable_of_countable F).aestronglyMeasurable).symm
  change ∫ a, F (g a) ∂replicaLaw c Q = _
  rw [h1, integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  have hm := mass_pos_bst c (Nat.lt_succ_iff.mp j.2)
  rw [smul_eq_mul, map_measureReal_apply hgm (measurableSet_singleton _)]
  simp only [pairMass, Matrix.of_apply, F]
  rw [mul_div_cancel₀ _ hm.ne']
  congr 2
  ext a
  simp [hg, Prod.ext_iff, Fin.ext_iff]

/-- The mean of the overlap against a function of the depth. -/
private lemma slope_mean (Q : ℕ → Mat k) (W : Site N → ℕ → Mat 2) (hW : ∀ x, W x 0 = 0) :
    ∫ a, ∑ x, dotM (W x (c.meet (a 0).1 (a 1).1)) (ovl N v (a 0).2 (a 1).2 x) ∂replicaLaw c Q =
      ∑ x, stepPair c (slopeAt N c v Q x) (W x) := by
  rw [triple_mean c Q fun j i i' => ∑ x, dotM (W x j) (ovl N v i i' x)]
  simp only [stepPair]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Site N)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ c.r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    simp [hW]
  · have hS : ∀ x, slopeAt N c v Q x j = ∑ i, ∑ i', pairMass c Q j i i' • ovl N v i i' x := by
      intro x
      rw [slopeAt, ite_eq_right h0.ne', min_eq_left hj']
    simp only [hS, dotM_comm _ (W _ j), dotM_sum_right_bst, dotM_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Site N)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Site N)))]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun x _ => ?_
    ring

omit [NeZero k] in
private lemma tot_site (W : Site N → ℕ → Mat 2) (hW : ∀ x, W x 0 = 0) (J : ℕ) (i i' : Fin k) :
    tot (fun m => siteKer N v fun x => W x (m + 1) - W x m) J i i' =
      2 * ∑ x, dotM (W x J) (ovl N v i i' x) := by
  induction J with
  | zero => simp [tot, hW]
  | succ J ih =>
    have : tot (fun m => siteKer N v fun x => W x (m + 1) - W x m) (J + 1) =
        tot (fun m => siteKer N v fun x => W x (m + 1) - W x m) J +
          siteKer N v fun x => W x (J + 1) - W x J := Finset.sum_range_succ _ _
    rw [this, Matrix.add_apply, ih]
    simp only [siteKer, Matrix.of_apply, ← mul_add, ← Finset.sum_add_distrib, dotM_sub_left]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring

omit [NeZero k] in
private lemma tot_first (A : Mat k) (J : ℕ) (i i' : Fin k) :
    tot (fun m => if m = 0 then A else 0) J i i' = if J = 0 then 0 else A i i' := by
  rcases Nat.eq_zero_or_pos J with h | h
  · simp [tot, h]
  · rw [ite_eq_right h.ne', tot, Finset.sum_ite_eq']
    simp [h]

theorem best_vary (C : CascadeRecursion) (hc : 1 ≤ c.r) (hv : ∀ i x, v i x ∈ spinPairs)
    (hP : 0 ≤ P) (hp : ∀ x, Steps c.r P (p x)) (hB : β ^ 2 / 4 * (2 + P) ≤ B)
    (hδ : Perturb N c v δ) (h : IsBest N c β v δ T d p B τ s t u Y) (ht : 0 < t) :
    ∫ a, meetForm N c β v (a 0) (a 1) ∂replicaLaw c (fullQ N β v δ T d t u Y) ≤
      β ^ 2 / 4 * stepForm N c (slopeAt N c v (fullQ N β v δ T d t u Y))
        (slopeAt N c v (fullQ N β v δ T d t u Y)) - τ := by
  have hQ := fullQ_psd N c hδ h
  obtain ⟨⟨ht0, ht1, hu, hY⟩, hmin⟩ := h
  set Q := fullQ N β v δ T d t u Y with hQdef
  set S : Site N → ℕ → Mat 2 := slopeAt N c v Q with hS
  set κ : ℝ := β ^ 2 / 4 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hn : (0 : ℝ) < N.n := by exact_mod_cast N.positive
  have hSs : ∀ x, Steps c.r 2 (S x) := fun x => slope_steps N C c hc hv hQ x
  let w : Site N → ℕ → Mat 2 := fun x m => S x m + (1 : ℝ) • p x m
  have hw : ∀ x, Steps c.r (2 + 1 * P) (w x) := fun x => (hSs x).add (hp x) zero_le_one
  have hAw := actS_steps N hw
  let δ' : ℕ → Mat k := fun m =>
    (t * κ) • siteKer N v fun x => actS N w x (m + 1) - actS N w x m
  let ε' : ℕ → Mat k := fun m => if m = 0 then t • timeKer N β v else 0
  have hδ' : ∀ m, (δ' m).PosSemidef := fun m =>
    (siteKer_psd N v fun x => (hAw x).inc m).smul (by positivity)
  have hε' : ∀ m, (ε' m).PosSemidef := fun m => by
    simp only [ε']
    split_ifs
    · exact (timeKer_psd N β v).smul ht0
    · exact Matrix.PosSemidef.zero
  have hQε : ∀ m, (Q m - ε' m).PosSemidef := fun m => by
    have h1 := (siteKer_psd N v fun x => (actS_steps N hu x).inc m).add (pert_psd N c (T := T) (d := d) hδ Y m)
    convert! h1 using 1
    simp only [hQdef, fullQ, netQ, ε']
    abel
  have hlim := Phi_slope c hQ hδ' hε' hQε
  have hstepv : ∀ h : ℝ, 0 < h → h ≤ 1 →
      (Phi c (fun m => Q m + h • (δ' m - ε' m)) - Phi c Q) / h ≤
        -(N.n * (t * κ) * stepForm N c p w) + t * N.n * (κ * stepForm N c p p - τ) := by
    intro h h0 h1
    let u' : Site N → ℕ → Mat 2 := fun x m => u x m + (h * (t * κ)) • w x m
    have hm := hmin (t * (1 - h)) u' Y ⟨by nlinarith, by nlinarith, fun x => by
      refine ((hu x).add (hw x) (t := h * (t * κ)) (by positivity)).widen ?_
      have h2 := mul_le_mul_of_nonneg_left hB (mul_nonneg h0.le ht0)
      nlinarith, hY⟩
    have hfull : fullQ N β v δ T d (t * (1 - h)) u' Y = fun m => Q m + h • (δ' m - ε' m) := by
      funext m
      simp only [hQdef, fullQ, netQ, u', δ', ε', actS_add]
      have e1 : (fun x => actS N u x (m + 1) + (h * (t * κ)) • actS N w x (m + 1) -
          (actS N u x m + (h * (t * κ)) • actS N w x m)) =
          fun x => (actS N u x (m + 1) - actS N u x m) +
            (h * (t * κ)) • (actS N w x (m + 1) - actS N w x m) := by
        funext x
        rw [smul_sub]
        abel
      rw [e1, siteKer_add]
      split_ifs
      · ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        ring
      · ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply,
          smul_eq_mul]
        ring
    simp only [objective, hfull, u', stepForm_add, ← hκ, ← hQdef] at hm
    rw [div_le_iff₀ h0]
    nlinarith
  have hle := le_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with h hh
    exact hstepv h hh.1 hh.2)
  have hw0 : ∀ x, actS N w x 0 = 0 := fun x => (hAw x).zero
  have hT1 : ∀ a b : Joint c k, treeCov c δ' a b =
      2 * (t * κ) * ∑ x, dotM (actS N w x (c.meet a.1 b.1)) (ovl N v a.2 b.2 x) := fun a b => by
    simp only [treeCov, δ']
    rw [tot_smul_bst, tot_site N _ hw0]
    ring
  have hT2 : ∀ a b : Joint c k, treeCov c ε' a b = 2 * N.n * t * meetForm N c β v a b :=
    fun a b => by
    simp only [treeCov, ε', meetForm]
    rw [tot_first]
    split_ifs with h0
    · simp [avg]
    · simp only [avg, Matrix.smul_apply, timeKer, Matrix.of_apply, smul_eq_mul]
      field_simp
      ring
  have hI1 : Integrable (fun a : ℕ → Joint c k => treeCov c δ' (a 0) (a 1)) (replicaLaw c Q) :=
    triple_int c Q fun j i i' => tot δ' j i i'
  have hI2 : Integrable (fun a : ℕ → Joint c k => treeCov c ε' (a 0) (a 1)) (replicaLaw c Q) :=
    triple_int c Q fun j i i' => tot ε' j i i'
  rw [integral_sub hI1 hI2] at hle
  simp only [hT1, hT2] at hle
  rw [integral_const_mul, integral_const_mul, slope_mean N c Q _ hw0] at hle
  have hSw : ∑ x, stepPair c (S x) (actS N w x) = N.n * stepForm N c S w := by
    simp only [stepForm, avg]
    field_simp
  rw [hSw] at hle
  have hw1 : stepForm N c S w = stepForm N c S S + 1 * stepForm N c S p := stepForm_add N c S S p 1
  have hw2 : stepForm N c p w = stepForm N c p S + 1 * stepForm N c p p := stepForm_add N c p S p 1
  rw [hw1, hw2, stepForm_symm N c p S] at hle
  have hnt : 0 < N.n * t := mul_pos hn ht
  refine le_of_mul_le_mul_left ?_ hnt
  linarith

end SpinGlass.Aff
