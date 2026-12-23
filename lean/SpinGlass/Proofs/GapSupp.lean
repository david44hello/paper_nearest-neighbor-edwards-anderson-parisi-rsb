-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapDefs

/-! The quantile function of the Parisi measure. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

theorem quant_support (C : Cited) {β : ℝ} (hβ : 1 < β) {μ : ProbabilityMeasure Level}
    (hμ : IsParisiMeasure β μ) : ∃ Q u : ℝ, 0 < Q ∧ Q < 1 ∧ 0 < u ∧ u < 1 ∧
      (∀ s ∈ unitTime, quant μ s ≤ Q) ∧ (∀ s ∈ Ico u 1, quant μ s = Q) ∧
      ∀ x y, 0 ≤ x → x < y → y ≤ Q → ∃ s₁ s₂, 0 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ 1 ∧
        ∀ s ∈ Ioo s₁ s₂, x < quant μ s ∧ quant μ s < y := by
  obtain ⟨q, c, ρ, hq0, hq1, hc0, hc1, -, -, hmap, hsupp⟩ := C.fullSupport β hβ μ hμ
  have hmono : ∀ {s t : ℝ}, s ≤ t → cdf μ s ≤ cdf μ t := fun {s t} h =>
    measureReal_mono fun x hx => show (x : ℝ) ≤ t from le_trans (show (x : ℝ) ≤ s from hx) h
  have hα0 : ∀ t, 0 ≤ cdf μ t := fun t => measureReal_nonneg
  have hα1 : ∀ t, cdf μ t ≤ 1 := fun t => measureReal_le_one
  have hmeas : ∀ t : ℝ, MeasurableSet {x : Level | (x : ℝ) ≤ t} := fun t =>
    measurableSet_le measurable_subtype_coe measurable_const
  -- no mass above `q`
  have hnull : (μ : Measure Level) {x : Level | (q : ℝ) < x} = 0 := by
    have h1 : (μ : Measure Level).supportᶜ = {x : Level | (q : ℝ) < x} := by
      rw [hsupp]; ext x
      exact ⟨fun h => lt_of_not_ge (show ¬ (x : ℝ) ≤ q from h), fun h h' =>
        absurd (lt_of_lt_of_le (show (q : ℝ) < x from h) (show (x : ℝ) ≤ q from h')) (lt_irrefl _)⟩
    rw [← h1]
    exact Measure.support_mem_ae
  have htop : ∀ t, (q : ℝ) ≤ t → cdf μ t = 1 := fun t ht => by
    have h1 : (μ : Measure Level) {x : Level | (x : ℝ) ≤ t}ᶜ = 0 := by
      refine measure_mono_null (fun x hx => ?_) hnull
      exact lt_of_le_of_lt ht (not_le.mp hx)
    rw [cdf, Measure.real, (prob_compl_eq_zero_iff (hmeas t)).mp h1, ENNReal.toReal_one]
  -- the atom at `q`
  have hatom : ENNReal.ofReal c ≤ (μ : Measure Level) {q} := by
    have h1 : ({q} : Set Level) = (Subtype.val : Level → ℝ) ⁻¹' {(q : ℝ)} := by
      ext x; simp [Subtype.ext_iff]
    rw [h1, ← Measure.map_apply measurable_subtype_coe (measurableSet_singleton _), hmap,
      Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      indicator_of_mem (mem_singleton _)]
    simp
  have hbelow : ∀ t, t < (q : ℝ) → cdf μ t ≤ 1 - c := fun t ht => by
    have h1 : cdf μ t ≤ (μ : Measure Level).real {q}ᶜ := by
      refine measureReal_mono fun x hx => ?_
      intro h2
      rw [mem_singleton_iff.mp h2] at hx
      exact absurd (lt_of_le_of_lt hx ht) (lt_irrefl _)
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _)] at h1
    have h2 : c ≤ (μ : Measure Level).real {q} := by
      have h3 := ENNReal.toReal_mono (measure_ne_top _ _) hatom
      rwa [ENNReal.toReal_ofReal hc0.le] at h3
    linarith
  -- bounds of the quantile function
  have hfin : ∀ s, volume {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf μ t ≤ s} ≠ ⊤ := fun s =>
    ((measure_mono fun _ h => h.1).trans_lt measure_Ico_lt_top).ne
  have hqle : ∀ s t, 0 ≤ t → s < cdf μ t → quant μ s ≤ t := fun s t ht hst => by
    have hsub : {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf μ t ≤ s} ⊆ Ico 0 t := fun r hr => by
      refine ⟨hr.1.1, ?_⟩
      by_contra h1
      exact absurd (hst.trans_le ((hmono (not_lt.mp h1)).trans hr.2)) (lt_irrefl _)
    have h1 := measureReal_mono (μ := volume) hsub measure_Ico_lt_top.ne
    rwa [Real.volume_real_Ico_of_le ht, sub_zero] at h1
  have hqge : ∀ s t, 0 ≤ t → t ≤ 1 → (∀ r < t, cdf μ r ≤ s) → t ≤ quant μ s :=
    fun s t ht ht1 h => by
      have hsub : Ico 0 t ⊆ {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf μ t ≤ s} := fun r hr =>
        ⟨⟨hr.1, hr.2.trans_le ht1⟩, h r hr.2⟩
      have h1 := measureReal_mono (μ := volume) hsub (hfin s)
      rwa [Real.volume_real_Ico_of_le ht, sub_zero] at h1
  have hle : ∀ s ∈ unitTime, quant μ s ≤ q := fun s hs =>
    hqle s q hq0.le (by rw [htop q le_rfl]; exact hs.2)
  refine ⟨q, 1 - c, hq0, hq1, by linarith, by linarith, hle, fun s hs => ?_, ?_⟩
  · refine le_antisymm (hle s ⟨by linarith [hs.1], hs.2⟩) ?_
    exact hqge s q hq0.le hq1.le fun r hr => (hbelow r hr).trans hs.1
  · intro x y hx hxy hyq
    set x' := x + (y - x) / 3 with hx'
    set y' := x + 2 * (y - x) / 3 with hy'
    have h1 : x < x' := by rw [hx']; linarith
    have h2 : x' < y' := by rw [hx', hy']; linarith
    have h3 : y' < y := by rw [hy']; linarith
    -- the open interval between them has positive mass
    let m : Level := ⟨(x' + y') / 2, by linarith, by linarith⟩
    have hm : m ∈ (μ : Measure Level).support := by
      rw [hsupp]
      change (x' + y') / 2 ≤ (q : ℝ)
      linarith
    have hopen : IsOpen {z : Level | x' < (z : ℝ) ∧ (z : ℝ) < y'} :=
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    have hpos : 0 < (μ : Measure Level) {z : Level | x' < (z : ℝ) ∧ (z : ℝ) < y'} :=
      (Measure.mem_support_iff_forall m).mp hm _ (hopen.mem_nhds
        ⟨by change x' < (x' + y') / 2; linarith, by change (x' + y') / 2 < y'; linarith⟩)
    have hlt : cdf μ x' < cdf μ y' := by
      have h4 : (μ : Measure Level).real ({z : Level | (z : ℝ) ≤ x'} ∪
          {z : Level | x' < (z : ℝ) ∧ (z : ℝ) < y'}) ≤ cdf μ y' := by
        refine measureReal_mono fun z hz => ?_
        rcases hz with hz | hz
        · exact (show (z : ℝ) ≤ x' from hz).trans h2.le
        · exact hz.2.le
      have hd : Disjoint {z : Level | (z : ℝ) ≤ x'} {z : Level | x' < (z : ℝ) ∧ (z : ℝ) < y'} :=
        Set.disjoint_left.mpr fun z hz hz' => absurd (lt_of_lt_of_le hz'.1 hz) (lt_irrefl _)
      rw [measureReal_union hd hopen.measurableSet] at h4
      have h5 : 0 < (μ : Measure Level).real {z : Level | x' < (z : ℝ) ∧ (z : ℝ) < y'} :=
        ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
      change cdf μ x' + _ ≤ _ at h4
      linarith
    refine ⟨cdf μ x', cdf μ y', hα0 _, hlt, hα1 _, fun s hs => ⟨?_, ?_⟩⟩
    · exact h1.trans_le (hqge s x' (by linarith) (by linarith)
        fun r hr => (hmono hr.le).trans hs.1.le)
    · exact (hqle s y' (by linarith) hs.2).trans_lt h3

end SpinGlass.Gap
