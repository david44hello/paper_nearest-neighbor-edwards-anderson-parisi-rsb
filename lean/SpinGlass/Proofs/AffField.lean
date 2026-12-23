-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffDefs

/-! The marks of the tree: the covariance of the field, and the sum of two independent fields. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff
variable (c : FiniteLevels) {k : ℕ}

theorem ancestor_eq_iff (α γ : c.Leaf) (m : Fin c.r) :
    c.ancestor α (m + 1) = c.ancestor γ (m + 1) ↔ (m : ℕ) < c.meet α γ := by
  have hget : ∀ {L₁ L₂ : List ℕ}, L₁ = L₂ → ∀ (i : ℕ) (h₁ : i < L₁.length) (h₂ : i < L₂.length),
      L₁[i] = L₂[i] := by
    rintro _ _ rfl _ _ _; rfl
  constructor
  · intro h
    have hP : ∀ l : Fin c.r, l.val < (m : ℕ) + 1 → α l = γ l := by
      intro l hl
      have h₁ : l.val < (c.ancestor α (m + 1)).length := by
        simp only [FiniteLevels.ancestor, List.length_take, List.length_ofFn]
        omega
      have h₂ : l.val < (c.ancestor γ (m + 1)).length := by
        simp only [FiniteLevels.ancestor, List.length_take, List.length_ofFn]
        omega
      have heq := hget h l.val h₁ h₂
      simpa [FiniteLevels.ancestor] using heq
    exact Nat.lt_of_succ_le (Nat.le_findGreatest
      (P := fun j => ∀ l : Fin c.r, l.val < j → α l = γ l)
      (Nat.succ_le_of_lt m.isLt) hP)
  · intro h
    have hfg : ∀ l : Fin c.r, l.val < (c.meet α γ : ℕ) → α l = γ l :=
      Nat.findGreatest_spec (P := fun j => ∀ l : Fin c.r, l.val < j → α l = γ l)
        (Nat.zero_le c.r) (fun l hl => absurd hl (Nat.not_lt_zero _))
    refine List.ext_getElem ?_ ?_
    · simp only [FiniteLevels.ancestor, List.length_take, List.length_ofFn]
    · intro i hi₁ _
      have hi_lt : i < (m : ℕ) + 1 := by
        simp only [FiniteLevels.ancestor, List.length_take, List.length_ofFn] at hi₁
        omega
      have hi_r : i < c.r := by
        simp only [FiniteLevels.ancestor, List.length_take, List.length_ofFn] at hi₁
        omega
      simp only [FiniteLevels.ancestor, List.getElem_take, List.getElem_ofFn]
      exact hfg ⟨i, hi_r⟩ (Nat.lt_of_lt_of_le hi_lt (Nat.succ_le_of_lt h))

theorem meet_self (α : c.Leaf) : (c.meet α α : ℕ) = c.r :=
  le_antisymm (Nat.findGreatest_le c.r)
    (Nat.le_findGreatest (P := fun j => ∀ l : Fin c.r, l.val < j → α l = α l)
      le_rfl fun _ _ => rfl)

theorem meet_comm (α γ : c.Leaf) : c.meet α γ = c.meet γ α := by
  apply Fin.ext
  have hle : ∀ α' γ' : c.Leaf, (c.meet α' γ' : ℕ) ≤ (c.meet γ' α' : ℕ) := fun α' γ' => by
    have hfg : ∀ l : Fin c.r, l.val < (c.meet α' γ' : ℕ) → α' l = γ' l :=
      Nat.findGreatest_spec (P := fun j => ∀ l : Fin c.r, l.val < j → α' l = γ' l)
        (Nat.zero_le c.r) (fun l hl => absurd hl (Nat.not_lt_zero _))
    exact Nat.le_findGreatest (P := fun j => ∀ l : Fin c.r, l.val < j → γ' l = α' l)
      (Nat.findGreatest_le c.r) fun l hl => (hfg l hl).symm
  exact le_antisymm (hle α γ) (hle γ α)

private lemma mat_symm {A : Mat k} (hA : A.PosSemidef) (i j : Fin k) : A i j = A j i := by
  have h : A.conjTranspose = A := hA.isHermitian
  have hij := congr_fun (congr_fun h j) i
  simpa [Matrix.conjTranspose_apply] using hij

private lemma sum_fin_lt_eq_sum_range {r n : ℕ} (hn : n ≤ r) (f : ℕ → ℝ) :
    ∑ m : Fin r, (if (m : ℕ) < n then f m else 0) = ∑ l ∈ Finset.range n, f l := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l < n then f l else 0), ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private def quad (A : Mat k) (x : Vec k) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, x i * A i j * x j

private lemma quad_nonneg {A : Mat k} (hA : A.PosSemidef) (x : Vec k) : 0 ≤ quad A x := by
  have h := hA.dotProduct_mulVec_nonneg (fun i => x i)
  refine h.trans_eq ?_
  simp only [quad, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum,
    mul_assoc]

private lemma quad_smul (A : Mat k) (r : ℝ) (x : Vec k) :
    quad A (r • x) = r ^ 2 * quad A x := by
  have hsmul : ∀ i : Fin k, (r • x) i = r * x i := fun i => by simp
  simp only [quad, hsmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma quad_add_sq_smul (A B : Mat k) (y : ℝ) (x : Vec k) :
    quad (A + y ^ 2 • B) x = quad A x + quad B (y • x) := by
  rw [quad_smul]
  simp only [quad, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma posSemidef_add_sq_smul {A B : Mat k} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (y : ℝ) : (A + y ^ 2 • B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · change (A + y ^ 2 • B).conjTranspose = A + y ^ 2 • B
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
      hA.isHermitian, hB.isHermitian]
  · have h1 := hA.dotProduct_mulVec_nonneg x
    have h2 := hB.dotProduct_mulVec_nonneg x
    have heq : dotProduct (star x) ((A + y ^ 2 • B).mulVec x) =
        dotProduct (star x) (A.mulVec x) + y ^ 2 * dotProduct (star x) (B.mulVec x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Pi.star_apply, star_trivial, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    change 0 ≤ dotProduct (star x) ((A + y ^ 2 • B).mulVec x)
    rw [heq]
    exact add_nonneg h1 (mul_nonneg (sq_nonneg y) h2)

private def verts (t : Finset (Joint c k)) : Finset (Fin c.r × List ℕ) :=
  t.biUnion fun s => Finset.univ.image fun m : Fin c.r => (m, c.ancestor s.1 (m + 1))

private def coeff (t : Finset (Joint c k)) (a : Joint c k → ℝ) (v : Fin c.r × List ℕ) : Vec k :=
  WithLp.toLp 2 fun i : Fin k =>
    ∑ s ∈ t, if c.ancestor s.1 (v.1 + 1) = v.2 ∧ s.2 = i then a s else 0

private lemma coeff_apply (t : Finset (Joint c k)) (a : Joint c k → ℝ)
    (v : Fin c.r × List ℕ) (i : Fin k) :
    coeff c t a v i = ∑ s ∈ t, if c.ancestor s.1 (v.1 + 1) = v.2 ∧ s.2 = i then a s else 0 :=
  rfl

private lemma verts_filter_ancestor {t : Finset (Joint c k)} {s : Joint c k} (hs : s ∈ t) :
    (verts c t).filter (fun v => c.ancestor s.1 (v.1 + 1) = v.2) =
      Finset.univ.image fun m : Fin c.r => (m, c.ancestor s.1 (m + 1)) := by
  ext ⟨m, L⟩
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hL⟩
    exact ⟨m, rfl, hL⟩
  · rintro ⟨m', rfl, rfl⟩
    exact ⟨Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨m', Finset.mem_univ _, rfl⟩⟩, rfl⟩

private lemma sum_coeff_mul (t : Finset (Joint c k)) (a : Joint c k → ℝ)
    (v : Fin c.r × List ℕ) (f : Fin k → ℝ) :
    ∑ i : Fin k, coeff c t a v i * f i =
      ∑ s ∈ t, if c.ancestor s.1 (v.1 + 1) = v.2 then a s * f s.2 else 0 := by
  simp only [coeff_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hanc : c.ancestor s.1 (v.1 + 1) = v.2 <;> simp [hanc]

private lemma sum_field_eq_sum_verts (t : Finset (Joint c k)) (a : Joint c k → ℝ)
    (ω : Marks c k) :
    ∑ s ∈ t, a s * field c ω s =
      ∑ v ∈ verts c t, ∑ i : Fin k, coeff c t a v i * ω v i := by
  have hstep : ∀ v : Fin c.r × List ℕ,
      ∑ i : Fin k, coeff c t a v i * ω v i =
        ∑ s ∈ t, if c.ancestor s.1 (v.1 + 1) = v.2 then a s * ω v s.2 else 0 :=
    fun v => sum_coeff_mul c t a v fun i => ω v i
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← Finset.sum_filter, verts_filter_ancestor c hs,
    Finset.sum_image (fun m₁ _ m₂ _ h => congrArg Prod.fst h), field, Finset.mul_sum]

private lemma sum_treeCov_eq_sum_quad (Q : ℕ → Mat k) (t : Finset (Joint c k))
    (a : Joint c k → ℝ) :
    ∑ s ∈ t, ∑ s' ∈ t, a s * a s' * treeCov c Q s s' =
      ∑ v ∈ verts c t, quad (Q v.1) (coeff c t a v) := by
  have hquad : ∀ v : Fin c.r × List ℕ,
      quad (Q v.1) (coeff c t a v) =
        ∑ s ∈ t, ∑ s' ∈ t,
          if c.ancestor s.1 (v.1 + 1) = v.2 ∧ c.ancestor s'.1 (v.1 + 1) = v.2
          then a s * a s' * Q v.1 s.2 s'.2 else 0 := by
    intro v
    have h1 : quad (Q v.1) (coeff c t a v) =
        ∑ i : Fin k, coeff c t a v i * ∑ j : Fin k, coeff c t a v j * Q v.1 i j := by
      unfold quad
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1]
    have h2 : ∀ i : Fin k,
        ∑ j : Fin k, coeff c t a v j * Q v.1 i j =
          ∑ s' ∈ t, if c.ancestor s'.1 (v.1 + 1) = v.2 then a s' * Q v.1 i s'.2 else 0 :=
      fun i => sum_coeff_mul c t a v (Q v.1 i)
    simp_rw [h2]
    rw [sum_coeff_mul c t a v
      (fun i => ∑ s' ∈ t, if c.ancestor s'.1 (v.1 + 1) = v.2 then a s' * Q v.1 i s'.2 else 0)]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1s : c.ancestor s.1 (v.1 + 1) = v.2
    · simp only [h1s, true_and, if_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      by_cases h2s : c.ancestor s'.1 (v.1 + 1) = v.2 <;> simp [h2s, mul_assoc]
    · simp [h1s]
  symm
  simp_rw [hquad]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  have hite : ∀ v : Fin c.r × List ℕ,
      (if c.ancestor s.1 (v.1 + 1) = v.2 ∧ c.ancestor s'.1 (v.1 + 1) = v.2
       then a s * a s' * Q v.1 s.2 s'.2 else 0) =
      if c.ancestor s.1 (v.1 + 1) = v.2
      then (if c.ancestor s'.1 (v.1 + 1) = v.2 then a s * a s' * Q v.1 s.2 s'.2 else 0)
      else 0 := fun v => by split_ifs <;> simp_all
  simp_rw [hite]
  rw [← Finset.sum_filter, verts_filter_ancestor c hs,
    Finset.sum_image (fun m₁ _ m₂ _ h => congrArg Prod.fst h)]
  have hpull : ∀ m : Fin c.r,
      (if c.ancestor s'.1 (m + 1) = c.ancestor s.1 (m + 1)
       then a s * a s' * Q m s.2 s'.2 else 0) =
      a s * a s' * (if (m : ℕ) < c.meet s.1 s'.1 then Q m s.2 s'.2 else 0) := by
    intro m
    have hiff : c.ancestor s'.1 (m + 1) = c.ancestor s.1 (m + 1) ↔ (m : ℕ) < c.meet s.1 s'.1 := by
      rw [ancestor_eq_iff c s'.1 s.1 m, meet_comm c s'.1 s.1]
    by_cases h : (m : ℕ) < c.meet s.1 s'.1
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
  dsimp only
  simp_rw [hpull, ← Finset.mul_sum]
  rw [sum_fin_lt_eq_sum_range (Nat.lt_succ_iff.mp (c.meet s.1 s'.1).isLt) (fun l => Q l s.2 s'.2)]
  simp only [treeCov, tot, Matrix.sum_apply]

private lemma isProbabilityMeasure_gauss {A : Mat k} (_hA : A.PosSemidef) :
    IsProbabilityMeasure (gauss A) := by
  unfold gauss
  infer_instance

private lemma sum_mul_eq_inner (x y : Vec k) :
    ∑ j : Fin k, x j * y j = inner ℝ x y := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp <;> ring

private lemma charFun_gauss_eq {A : Mat k} (hA : A.PosSemidef) (t : Vec k) :
    charFun (gauss A) t = Complex.exp (-((quad A t : ℂ) / 2)) := by
  unfold gauss
  first
    | rw [charFun_multivariateGaussian hA]
    | rw [charFun_multivariateGaussian _ hA]
    | rw [charFun_multivariateGaussian _ _ hA]
    | rw [charFun_multivariateGaussian]
  congr 1
  simp [quad, dotProduct, Matrix.mulVec, PiLp.inner_apply]
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma integral_prod_mul_complex {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℂ} {g : β → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ x, ‖f x‖ ≤ 1) (hgb : ∀ y, ‖g y‖ ≤ 1) :
    ∫ p : α × β, f p.1 * g p.2 ∂(μ.prod ν) = (∫ x, f x ∂μ) * (∫ y, g y ∂ν) := by
  have hint : Integrable (fun p : α × β => f p.1 * g p.2) (μ.prod ν) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    calc ‖f p.1 * g p.2‖ = ‖f p.1‖ * ‖g p.2‖ := norm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (hfb p.1) (hgb p.2) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [integral_prod _ hint]
  simp_rw [integral_const_mul, integral_mul_const]

private lemma norm_prod_fin_le_one :
    ∀ {n : ℕ} (g : Fin n → ℂ), (∀ i, ‖g i‖ ≤ 1) → ‖∏ i : Fin n, g i‖ ≤ 1
  | 0, _, _ => by simp
  | _ + 1, g, hg => by
    rw [Fin.prod_univ_succ, norm_mul]
    exact (mul_le_mul (hg 0) (norm_prod_fin_le_one (fun j => g j.succ) (fun j => hg j.succ))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma integral_pi_fin_prod_complex {E : Type*} [MeasurableSpace E] :
    ∀ {n : ℕ} (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
      (f : Fin n → E → ℂ),
      (∀ i, Measurable (f i)) → (∀ i x, ‖f i x‖ ≤ 1) →
      ∫ u : Fin n → E, (∏ i : Fin n, f i (u i)) ∂Measure.pi μ =
        ∏ i : Fin n, ∫ x, f i x ∂μ i
  | 0, μ, _, f, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, one_smul]
  | n + 1, μ, _, f, hf_meas, hf_bound => by
    let g : E × (Fin n → E) → (Fin (n + 1) → E) := fun p => Fin.cons p.1 p.2
    have hg : Measurable g := by
      rw [measurable_pi_iff]
      intro i
      refine Fin.cases ?_ ?_ i
      · simp only [g, Fin.cons_zero]
        exact measurable_fst
      · intro j
        simp only [g, Fin.cons_succ]
        exact (measurable_pi_apply j).comp measurable_snd
    have hmap : ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)).map g = Measure.pi μ := by
      first | apply Measure.pi_eq | (symm; apply Measure.pi_eq)
      intro s hs
      rw [Measure.map_apply hg (MeasurableSet.univ_pi hs)]
      have hpre : g ⁻¹' Set.univ.pi s = s 0 ×ˢ Set.univ.pi (fun j : Fin n => s j.succ) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, g, Fin.forall_fin_succ,
          Fin.cons_zero, Fin.cons_succ]
      rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]
    have hprod_meas : Measurable (fun u : Fin (n + 1) → E => ∏ i : Fin (n + 1), f i (u i)) :=
      Finset.measurable_prod Finset.univ fun i _ => (hf_meas i).comp (measurable_pi_apply i)
    rw [← hmap, integral_map hg.aemeasurable hprod_meas.aestronglyMeasurable]
    have hrew : (fun p : E × (Fin n → E) => ∏ i : Fin (n + 1), f i (g p i)) =
        fun p : E × (Fin n → E) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
      ext p
      simp only [g, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hrew]
    have htail_meas : Measurable (fun v : Fin n → E => ∏ j : Fin n, f j.succ (v j)) :=
      Finset.measurable_prod Finset.univ fun j _ => (hf_meas j.succ).comp (measurable_pi_apply j)
    have htail_bound : ∀ v : Fin n → E, ‖∏ j : Fin n, f j.succ (v j)‖ ≤ 1 := fun v =>
      norm_prod_fin_le_one (fun j => f j.succ (v j)) (fun j => hf_bound j.succ (v j))
    rw [integral_prod_mul_complex (hf_meas 0) htail_meas (hf_bound 0) htail_bound,
      integral_pi_fin_prod_complex (fun j : Fin n => μ j.succ) (fun j => f j.succ)
        (fun j => hf_meas j.succ) (fun j => hf_bound j.succ)]
    exact (Fin.prod_univ_succ fun i : Fin (n + 1) => ∫ x, f i x ∂μ i).symm

private lemma integral_pi_prod_complex {α E : Type*} [Fintype α] [MeasurableSpace E]
    (μ : α → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (f : α → E → ℂ) (hf_meas : ∀ i, Measurable (f i)) (hf_bound : ∀ i x, ‖f i x‖ ≤ 1) :
    ∫ u : α → E, (∏ i : α, f i (u i)) ∂Measure.pi μ = ∏ i : α, ∫ x, f i x ∂μ i := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let φ : (Fin (Fintype.card α) → E) → (α → E) := fun v a => v (e a)
  have hφ : Measurable φ := by
    rw [measurable_pi_iff]
    intro a
    exact measurable_pi_apply (e a)
  have hmap : (Measure.pi fun j : Fin (Fintype.card α) => μ (e.symm j)).map φ = Measure.pi μ := by
    first | apply Measure.pi_eq | (symm; apply Measure.pi_eq)
    intro s hs
    rw [Measure.map_apply hφ (MeasurableSet.univ_pi hs)]
    have hpre : φ ⁻¹' Set.univ.pi s = Set.univ.pi (fun j : Fin (Fintype.card α) => s (e.symm j)) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_univ_pi, φ]
      constructor
      · intro h j
        exact Eq.mp (congrArg (fun j' => v j' ∈ s (e.symm j)) (e.apply_symm_apply j)) (h (e.symm j))
      · intro h a
        exact Eq.mp (congrArg (fun x => v (e a) ∈ s x) (e.symm_apply_apply a)) (h (e a))
    rw [hpre, Measure.pi_pi]
    exact e.symm.prod_comp fun a => μ a (s a)
  have hprod_meas : Measurable (fun u : α → E => ∏ i : α, f i (u i)) :=
    Finset.measurable_prod Finset.univ fun i _ => (hf_meas i).comp (measurable_pi_apply i)
  rw [← hmap, integral_map hφ.aemeasurable hprod_meas.aestronglyMeasurable]
  have hrew : (fun v : Fin (Fintype.card α) → E => ∏ i : α, f i (φ v i)) =
      fun v : Fin (Fintype.card α) → E => ∏ j : Fin (Fintype.card α), f (e.symm j) (v j) := by
    ext v
    dsimp only [φ]
    rw [← e.symm.prod_comp (fun i => f i (v (e i)))]
    simp only [Equiv.apply_symm_apply]
  rw [hrew, integral_pi_fin_prod_complex (fun j => μ (e.symm j)) (fun j => f (e.symm j))
    (fun j => hf_meas (e.symm j)) (fun j => hf_bound (e.symm j))]
  exact e.symm.prod_comp fun i => ∫ x, f i x ∂μ i

private lemma infinitePi_gauss_sum_law {ι : Type*} {Q : ι → Mat k}
    (hQ : ∀ i, (Q i).PosSemidef) (Z : Finset ι) (b : ι → Vec k) :
    (Measure.infinitePi fun i => gauss (Q i)).map
        (fun ω => ∑ i ∈ Z, ∑ j : Fin k, b i j * ω i j) =
      gaussianReal 0 (∑ i ∈ Z, quad (Q i) (b i)).toNNReal := by
  haveI : ∀ i : ι, IsProbabilityMeasure (gauss (Q i)) :=
    fun i => isProbabilityMeasure_gauss (hQ i)
  have hres : Measurable (Z.restrict : (ι → Vec k) → (Z → Vec k)) := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_pi_apply i.1
  have hg : Measurable (fun u : Z → Vec k => ∑ i : Z, inner ℝ (b i.1) (u i)) :=
    Finset.measurable_sum Finset.univ fun i _ =>
      (continuous_const.inner continuous_id).measurable.comp (measurable_pi_apply i)
  have hcomp : (fun ω : ι → Vec k => ∑ i ∈ Z, ∑ j : Fin k, b i j * ω i j) =
      (fun u : Z → Vec k => ∑ i : Z, inner ℝ (b i.1) (u i)) ∘ Z.restrict := by
    ext ω
    simp only [Function.comp_apply, sum_mul_eq_inner]
    change ∑ i ∈ Z, inner ℝ (b i) (ω i) = ∑ i : Z, inner ℝ (b i.1) (ω i.1)
    rw [Finset.univ_eq_attach, Finset.sum_attach Z (fun i => inner ℝ (b i) (ω i))]
  rw [hcomp, ← Measure.map_map hg hres, Measure.infinitePi_map_restrict]
  haveI : IsProbabilityMeasure
      ((Measure.pi fun i : Z => gauss (Q i.1)).map
        (fun u : Z → Vec k => ∑ i : Z, inner ℝ (b i.1) (u i))) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcf : ∀ t : ℝ,
      charFun ((Measure.pi fun i : Z => gauss (Q i.1)).map
          (fun u : Z → Vec k => ∑ i : Z, inner ℝ (b i.1) (u i))) t =
        charFun (gaussianReal 0 (∑ i ∈ Z, quad (Q i) (b i)).toNNReal) t := by
    intro t
    have hcont : Continuous (fun x : ℝ => Complex.exp ((inner ℝ x t : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)
    rw [charFun_apply, integral_map hg.aemeasurable hcont.aestronglyMeasurable]
    have hinner : ∀ r s : ℝ, inner ℝ r s = r * s := fun r s => by simp; ring
    have hprod :
        (fun u : Z → Vec k =>
          Complex.exp ((inner ℝ (∑ i : Z, inner ℝ (b i.1) (u i)) t : ℂ) * Complex.I)) =
        fun u : Z → Vec k =>
          ∏ i : Z, Complex.exp ((inner ℝ (u i) (t • b i.1) : ℂ) * Complex.I) := by
      ext u
      rw [← Complex.exp_sum]
      congr 1
      rw [← Finset.sum_mul, ← Complex.ofReal_sum]
      congr 2
      rw [hinner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right, real_inner_comm]
      ring
    rw [hprod, integral_pi_prod_complex
      (μ := fun i : Z => gauss (Q i.1))
      (f := fun (i : Z) (x : Vec k) => Complex.exp ((inner ℝ x (t • b i.1) : ℂ) * Complex.I))
      (fun i => (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).measurable)
      (fun i x => by rw [Complex.norm_exp]; simp)]
    simp_rw [← charFun_apply]
    have hcf_i : ∀ i : Z,
        charFun (gauss (Q i.1)) (t • b i.1) =
          Complex.exp (-(((t : ℂ) ^ 2 * (quad (Q i.1) (b i.1) : ℂ)) / 2)) := by
      intro i
      rw [charFun_gauss_eq (hQ i.1), quad_smul]
      push_cast
      rfl
    simp_rw [hcf_i]
    rw [← Complex.exp_sum, charFun_gaussianReal]
    congr 1
    have h0 : 0 ≤ ∑ i ∈ Z, quad (Q i) (b i) :=
      Finset.sum_nonneg fun i _ => quad_nonneg (hQ i) (b i)
    have hnnR : ((∑ i ∈ Z, quad (Q i) (b i)).toNNReal : ℝ) = ∑ i ∈ Z, quad (Q i) (b i) :=
      Real.coe_toNNReal _ h0
    have hnnC : (((∑ i ∈ Z, quad (Q i) (b i)).toNNReal : NNReal) : ℂ) =
        ((∑ i ∈ Z, quad (Q i) (b i) : ℝ) : ℂ) := by
      exact_mod_cast hnnR
    push_cast
    simp only [mul_zero, zero_mul, zero_sub, sub_zero]
    try rw [hnnR]
    try rw [hnnC]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach Z (fun i => -(((t : ℂ) ^ 2 * (quad (Q i) (b i) : ℂ)) / 2))]
    push_cast
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  first | exact Measure.ext_of_charFun (funext hcf) | exact Measure.ext_of_charFun hcf

/-- The field of the marks is Gaussian with the covariance `treeCov`. -/
theorem field_gauss {Q : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef) :
    GaussField (marksLaw c Q) (field c) (treeCov c Q) where
  meas s := by
    unfold field
    refine Finset.measurable_sum Finset.univ fun m _ => ?_
    exact ((EuclideanSpace.proj s.2 : Vec k →L[ℝ] ℝ).continuous.measurable).comp
      (measurable_pi_apply _)
  symm s s' := by
    rw [treeCov, treeCov, meet_comm c s.1 s'.1]
    simp only [tot, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun l _ => mat_symm (hQ l) s.2 s'.2
  psd t a := by
    rw [sum_treeCov_eq_sum_quad c Q t a]
    exact Finset.sum_nonneg fun v _ => quad_nonneg (hQ v.1) _
  law t a := by
    have hfun : (fun ω : Marks c k => ∑ s ∈ t, a s * field c ω s) =
        fun ω => ∑ v ∈ verts c t, ∑ i : Fin k, coeff c t a v i * ω v i :=
      funext (sum_field_eq_sum_verts c t a)
    rw [hfun, sum_treeCov_eq_sum_quad c Q t a]
    unfold marksLaw
    exact infinitePi_gauss_sum_law (Q := fun v : Fin c.r × List ℕ => Q v.1)
      (fun v => hQ v.1) (verts c t) (coeff c t a)

private lemma gauss_add_smul {A B : Mat k} (hA : A.PosSemidef) (hB : B.PosSemidef) (y : ℝ) :
    ((gauss A).prod (gauss B)).map (fun p : Vec k × Vec k => p.1 + y • p.2) =
      gauss (A + y ^ 2 • B) := by
  haveI : IsProbabilityMeasure (gauss A) := isProbabilityMeasure_gauss hA
  haveI : IsProbabilityMeasure (gauss B) := isProbabilityMeasure_gauss hB
  have hAB : (A + y ^ 2 • B).PosSemidef := posSemidef_add_sq_smul hA hB y
  haveI : IsProbabilityMeasure (gauss (A + y ^ 2 • B)) := isProbabilityMeasure_gauss hAB
  have hf : Measurable (fun p : Vec k × Vec k => p.1 + y • p.2) :=
    measurable_fst.add (measurable_snd.const_smul y)
  haveI : IsProbabilityMeasure
      (((gauss A).prod (gauss B)).map (fun p : Vec k × Vec k => p.1 + y • p.2)) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcf : ∀ t : Vec k,
      charFun (((gauss A).prod (gauss B)).map (fun p : Vec k × Vec k => p.1 + y • p.2)) t =
        charFun (gauss (A + y ^ 2 • B)) t := by
    intro t
    have hcont : Continuous (fun x : Vec k => Complex.exp ((inner ℝ x t : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)
    rw [charFun_apply, integral_map hf.aemeasurable hcont.aestronglyMeasurable]
    have hmul :
        (fun p : Vec k × Vec k => Complex.exp ((inner ℝ (p.1 + y • p.2) t : ℂ) * Complex.I)) =
        fun p => Complex.exp ((inner ℝ p.1 t : ℂ) * Complex.I) *
          Complex.exp ((inner ℝ p.2 (y • t) : ℂ) * Complex.I) := by
      ext p
      rw [inner_add_left, real_inner_smul_left, ← real_inner_smul_right,
        Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hmul, integral_prod_mul_complex
      (f := fun x : Vec k => Complex.exp ((inner ℝ x t : ℂ) * Complex.I))
      (g := fun x : Vec k => Complex.exp ((inner ℝ x (y • t) : ℂ) * Complex.I))
      hcont.measurable
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).measurable
      (fun x => by rw [Complex.norm_exp]; simp)
      (fun x => by rw [Complex.norm_exp]; simp),
      ← charFun_apply, ← charFun_apply]
    rw [charFun_gauss_eq hA, charFun_gauss_eq hB, charFun_gauss_eq hAB, ← Complex.exp_add,
      quad_add_sq_smul]
    congr 1
    push_cast
    ring
  first | exact Measure.ext_of_charFun (funext hcf) | exact Measure.ext_of_charFun hcf

private lemma marksLaw_add_smul {Q δ : ℕ → Mat k}
    (hQ : ∀ m, (Q m).PosSemidef) (hδ : ∀ m, (δ m).PosSemidef) (y : ℝ) :
    ((marksLaw c Q).prod (marksLaw c δ)).map
        (fun p : Marks c k × Marks c k => fun v => p.1 v + y • p.2 v) =
      marksLaw c (fun m => Q m + y ^ 2 • δ m) := by
  haveI : ∀ z : Fin c.r × List ℕ, IsProbabilityMeasure (gauss (Q z.1)) :=
    fun z => isProbabilityMeasure_gauss (hQ z.1)
  haveI : ∀ z : Fin c.r × List ℕ, IsProbabilityMeasure (gauss (δ z.1)) :=
    fun z => isProbabilityMeasure_gauss (hδ z.1)
  haveI : ∀ z : Fin c.r × List ℕ, IsProbabilityMeasure (gauss (Q z.1 + y ^ 2 • δ z.1)) :=
    fun z => isProbabilityMeasure_gauss (posSemidef_add_sq_smul (hQ z.1) (hδ z.1) y)
  have hadd : Measurable (fun p : Marks c k × Marks c k => fun v => p.1 v + y • p.2 v) := by
    rw [measurable_pi_iff]
    intro v
    exact ((measurable_pi_apply v).comp measurable_fst).add
      (((measurable_pi_apply v).comp measurable_snd).const_smul y)
  have hadd₁ : Measurable (fun p : Vec k × Vec k => p.1 + y • p.2) :=
    measurable_fst.add (measurable_snd.const_smul y)
  unfold marksLaw
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply hadd (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let S : Set ((s → Vec k) × (s → Vec k)) :=
    (fun q : (s → Vec k) × (s → Vec k) => fun i : s => q.1 i + y • q.2 i) ⁻¹'
      (Set.univ.pi fun i : s => t i.1)
  have hS : MeasurableSet S := by
    refine (MeasurableSet.univ_pi fun i : s => ht i.1).preimage ?_
    rw [measurable_pi_iff]
    intro i
    exact ((measurable_pi_apply i).comp measurable_fst).add
      (((measurable_pi_apply i).comp measurable_snd).const_smul y)
  have hres : Measurable (s.restrict : Marks c k → (s → Vec k)) := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_pi_apply i.1
  have hmp1 : MeasurePreserving s.restrict
      (Measure.infinitePi fun z : Fin c.r × List ℕ => gauss (Q z.1))
      (Measure.pi fun z : s => gauss (Q z.1.1)) :=
    ⟨hres, Measure.infinitePi_map_restrict (fun z : Fin c.r × List ℕ => gauss (Q z.1))⟩
  have hmp2 : MeasurePreserving s.restrict
      (Measure.infinitePi fun z : Fin c.r × List ℕ => gauss (δ z.1))
      (Measure.pi fun z : s => gauss (δ z.1.1)) :=
    ⟨hres, Measure.infinitePi_map_restrict (fun z : Fin c.r × List ℕ => gauss (δ z.1))⟩
  have hmpProd := hmp1.prod hmp2
  have hpre1 :
      (fun p : Marks c k × Marks c k => fun v => p.1 v + y • p.2 v) ⁻¹'
        Set.pi (s : Set (Fin c.r × List ℕ)) t =
      Prod.map s.restrict s.restrict ⁻¹' S := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, S, Set.mem_univ, forall_true_left,
      Prod.map_apply]
    constructor
    · intro h i
      exact h i.1 i.2
    · intro h i hi
      exact h ⟨i, hi⟩
  rw [hpre1, ← Measure.map_apply hmpProd.measurable hS, hmpProd.map_eq]
  let e := MeasurableEquiv.arrowProdEquivProdArrow (Vec k) (Vec k) s
  have hmpe : MeasurePreserving e
      (Measure.pi fun z : s => (gauss (Q z.1.1)).prod (gauss (δ z.1.1)))
      ((Measure.pi fun z : s => gauss (Q z.1.1)).prod (Measure.pi fun z : s => gauss (δ z.1.1))) :=
    measurePreserving_arrowProdEquivProdArrow (Vec k) (Vec k) s
      (fun z : s => gauss (Q z.1.1)) (fun z : s => gauss (δ z.1.1))
  rw [← hmpe.map_eq, Measure.map_apply hmpe.measurable hS]
  have hpre2 : e ⁻¹' S =
      Set.univ.pi fun z : s => (fun p : Vec k × Vec k => p.1 + y • p.2) ⁻¹' t z.1 := by
    ext g
    simp only [Set.mem_preimage, S, Set.mem_univ_pi]
    rfl
  rw [hpre2, Measure.pi_pi]
  have hfac : ∀ z : s,
      ((gauss (Q z.1.1)).prod (gauss (δ z.1.1)))
        ((fun p : Vec k × Vec k => p.1 + y • p.2) ⁻¹' t z.1) =
      gauss (Q z.1.1 + y ^ 2 • δ z.1.1) (t z.1) := by
    intro z
    rw [← Measure.map_apply hadd₁ (ht z.1), gauss_add_smul (hQ z.1.1) (hδ z.1.1) y]
  simp_rw [hfac]
  rw [Finset.univ_eq_attach, Finset.prod_attach s (fun z => gauss (Q z.1 + y ^ 2 • δ z.1) (t z))]

private lemma prod_assoc_map_snd {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {f : β × γ → δ} (hf : Measurable f) :
    ((μ.prod ν).prod ρ).map (fun z : (α × β) × γ => (z.1.1, f (z.1.2, z.2))) =
      μ.prod ((ν.prod ρ).map f) := by
  haveI : IsProbabilityMeasure ((ν.prod ρ).map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hg : Measurable (fun z : (α × β) × γ => (z.1.1, f (z.1.2, z.2))) :=
    (measurable_fst.comp measurable_fst).prodMk
      (hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply hg (hs.prod ht), Measure.prod_apply (hg (hs.prod ht))]
  have hpoint : ∀ p : α × β,
      ρ (Prod.mk p ⁻¹' ((fun z : (α × β) × γ => (z.1.1, f (z.1.2, z.2))) ⁻¹' (s ×ˢ t))) =
        s.indicator (1 : α → ENNReal) p.1 * ρ (Prod.mk p.2 ⁻¹' (f ⁻¹' t)) := by
    intro p
    by_cases hp : p.1 ∈ s
    · have hset :
          Prod.mk p ⁻¹' ((fun z : (α × β) × γ => (z.1.1, f (z.1.2, z.2))) ⁻¹' (s ×ˢ t)) =
            Prod.mk p.2 ⁻¹' (f ⁻¹' t) := by
        ext c
        simp [hp]
      rw [hset]
      simp [Set.indicator, hp]
    · have hemp :
          Prod.mk p ⁻¹' ((fun z : (α × β) × γ => (z.1.1, f (z.1.2, z.2))) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext c
        simp [hp]
      rw [hemp, measure_empty]
      simp [Set.indicator, hp]
  simp_rw [hpoint]
  have h1 : Measurable (s.indicator (1 : α → ENNReal)) :=
    (measurable_const : Measurable fun _ : α => (1 : ENNReal)).indicator hs
  rw [lintegral_prod_mul h1.aemeasurable (measurable_measure_prodMk_left (hf ht)).aemeasurable]
  rw [lintegral_indicator_one hs, ← Measure.prod_apply (hf ht), ← Measure.map_apply hf ht]

/-- The sum of two independent families of marks. -/
theorem world_add {Q δ : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef) (hδ : ∀ m, (δ m).PosSemidef)
    (y : ℝ) :
    ((worldLaw c Q).prod (marksLaw c δ)).map
        (fun z => ((z.1.1, fun v => z.1.2 v + y • z.2 v) : World c k)) =
      worldLaw c (fun m => Q m + y ^ 2 • δ m) := by
  haveI : ∀ z : Fin c.r × List ℕ, IsProbabilityMeasure (gauss (Q z.1)) :=
    fun z => isProbabilityMeasure_gauss (hQ z.1)
  haveI : ∀ z : Fin c.r × List ℕ, IsProbabilityMeasure (gauss (δ z.1)) :=
    fun z => isProbabilityMeasure_gauss (hδ z.1)
  haveI : IsProbabilityMeasure (marksLaw c Q) := by unfold marksLaw; infer_instance
  haveI : IsProbabilityMeasure (marksLaw c δ) := by unfold marksLaw; infer_instance
  have hf : Measurable (fun p : Marks c k × Marks c k => fun v => p.1 v + y • p.2 v) := by
    rw [measurable_pi_iff]
    intro v
    exact ((measurable_pi_apply v).comp measurable_fst).add
      (((measurable_pi_apply v).comp measurable_snd).const_smul y)
  unfold worldLaw
  rw [prod_assoc_map_snd FiniteLevels.envLaw (marksLaw c Q) (marksLaw c δ) hf,
    marksLaw_add_smul c hQ hδ y]

end SpinGlass.Aff
