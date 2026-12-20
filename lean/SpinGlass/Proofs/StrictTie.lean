-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Vector
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import SpinGlass.Proofs.PathCone
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs
variable {k : ℕ}

namespace PathCone

private abbrev dt := (volume : Measure ℝ).restrict unitTime

private def primitive (f : ℝ → ℝ) (t : ℝ) := ∫ s in Ico t 1, f s

private theorem primitive_cont {f : ℝ → ℝ} (hf : Integrable f dt) :
    ContinuousOn (primitive f) unitTime := by
  have hf' : IntegrableOn f (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one,integrableOn_Icc_iff_integrableOn_Ico]
    exact hf
  have hc := intervalIntegral.continuousOn_primitive_interval_left hf'
  rw [uIcc_of_le zero_le_one] at hc
  refine (hc.mono Ico_subset_Icc_self).congr ?_
  intro t ht
  rw [primitive,integral_Ico_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le ht.2.le).symm

private theorem fubini {f : ℝ → ℝ} (hf : Integrable f dt) :
    Integrable (primitive f) dt ∧ Integrable (fun s => s*f s) dt ∧
    (∫ t, primitive f t ∂dt) = ∫ s, s*f s ∂dt := by
  have : IsFiniteMeasure dt := by
    constructor
    rw [dt, Measure.restrict_apply_univ,unitTime,Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  let g (t s : ℝ) := if t ≤ s then f s else 0
  have hg : Integrable (Function.uncurry g) (dt.prod dt) := by
    have hi := (hf.comp_snd dt).indicator
      (measurableSet_le (measurable_fst (α := ℝ) (β := ℝ)) measurable_snd)
    exact hi
  have h1 : (fun t => ∫ s, g t s ∂dt) =ᵐ[dt] primitive f := by
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet unitTime from measurableSet_Ico)] with t ht
    change (∫ s in unitTime, (Ici t).indicator f s) = primitive f t
    rw [setIntegral_indicator measurableSet_Ici,primitive]
    rw [show unitTime ∩ Ici t = Ico t 1 by
      ext x
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ht.1.trans h.1,h.2⟩,h.1⟩⟩]
  have h2 : (fun s => ∫ t, g t s ∂dt) =ᵐ[dt] (fun s => s*f s) := by
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet unitTime from measurableSet_Ico)] with s hs
    change (∫ t in unitTime, (Iic s).indicator (fun _ => f s) t) = s*f s
    rw [setIntegral_indicator measurableSet_Iic]
    rw [show unitTime ∩ Iic s = Icc 0 s by
      ext t
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_lt hs.2⟩,h.2⟩⟩]
    rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hs.1,smul_eq_mul]
  refine ⟨hg.integral_prod_left.congr h1,hg.integral_prod_right.congr h2,?_⟩
  rw [← integral_congr_ae h1,← integral_congr_ae h2]
  exact integral_integral_swap hg

variable {p r : Path k}

private def proj (p : Path k) (x : Spin k) (s : ℝ) :=
  dotProduct x ((p s).mulVec x)
private def mass (p : Path k) (x : Spin k) := ∫ s, s * proj p x s ∂dt

private theorem proj_int (hp : QInf p) (x : Spin k) : Integrable (proj p x) dt :=
  (tail_test (show (0:ℝ) ∈ unitTime from ⟨le_rfl,zero_lt_one⟩) x hp.1).1

private theorem ordered_tails (hp : QInf p) (hr : QInf r) (h : dualLE p r) (x : Spin k) :
    primitive (proj p x) ≤ᵐ[dt] primitive (proj r x) := by
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet unitTime from measurableSet_Ico)] with t ht
  have he := h _ (tail_q2 ht x)
  rw [(tail_test ht x hp.1).2, (tail_test ht x hr.1).2] at he
  exact he

private theorem mass_mono (hp : QInf p) (hr : QInf r) (h : dualLE p r) (x : Spin k) :
    mass p x ≤ mass r x := by
  obtain ⟨hi,_,h1⟩ := fubini (proj_int hp x)
  obtain ⟨hj,_,h2⟩ := fubini (proj_int hr x)
  rw [mass,mass,← h1,← h2]
  exact integral_mono_ae hi hj (ordered_tails hp hr h x)

private theorem proj_equal (hp : QInf p) (hr : QInf r) (h : dualLE p r) (x : Spin k)
    (he : mass p x = mass r x) : proj p x =ᵐ[dt] proj r x := by
  have ip := proj_int hp x
  have ir := proj_int hr x
  obtain ⟨hi,_,h1⟩ := fubini ip
  obtain ⟨hj,_,h2⟩ := fubini ir
  rw [mass,mass,← h1,← h2] at he
  have hae := (integral_eq_iff_of_ae_le hi hj (ordered_tails hp hr h x)).mp he
  have hev := volume.eqOn_Ico_of_ae_eq hae (primitive_cont ip) (primitive_cont ir)
  exact agree_on_tails ip ir (fun _ ht => hev ht)


private def unit (i : Fin k) : Spin k := Pi.single i 1

private theorem mass_sum (hp : QInf p) :
    tie p = ∑ i : Fin k, mass p (unit i) := by
  have h (i : Fin k) (_ : i ∈ Finset.univ) :
      Integrable (fun s => s * proj p (unit i) s) dt :=
    (fubini (proj_int hp (unit i))).2.1
  unfold mass
  rw [← integral_finsetSum _ h]
  unfold tie
  congr 1
  funext s
  simp only [proj,unit,single_dotProduct,Matrix.mulVec_apply,dotProduct_single,
    Matrix.row_apply,mul_one,one_mul,Matrix.trace,Matrix.diag_apply,Finset.mul_sum]

private theorem parallelogram (hp : QInf p) (x y : Spin k) :
    mass p (x+y) + mass p (x-y) = 2 * (mass p x + mass p y) := by
  have hi (v : Spin k) := (fubini (proj_int hp v)).2.1
  unfold mass
  rw [← integral_add (hi _) (hi _), ← integral_add (hi _) (hi _),← integral_const_mul]
  congr 1
  funext s
  simp only [proj,Matrix.mulVec_add,Matrix.mulVec_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub]
  ring

/-- Right continuity upgrades almost-everywhere equality to equality
at every time, including time zero. -/
theorem canonical (hp : OrderedPath p) (hr : OrderedPath r)
    (he : p =ᵐ[volume.restrict unitTime] r) : p = r := by
  funext t
  by_cases ht : t ∈ unitTime
  · apply tendsto_nhds_unique_of_frequently_eq (hp.2.1 t ht).1 (hr.2.1 t ht).1
    intro hn
    obtain ⟨u,hu,hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hn
    have ht' : t < min u 1 := lt_min hu ht.2
    have hnull : volume (Ico t (min u 1)) = 0 := by
      have hall := (ae_restrict_iff' (μ := volume)
        (show MeasurableSet unitTime from measurableSet_Ico)).mp he
      apply measure_mono_null _ (ae_iff.mp hall)
      intro s hs h
      exact hsub (show s ∈ Ico t u from ⟨hs.1,hs.2.trans_le (min_le_left _ _)⟩)
        (h ⟨ht.1.trans hs.1,hs.2.trans_le (min_le_right _ _)⟩)
    rw [Real.volume_Ico] at hnull
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht')).ne' hnull
  · rw [hp.1 t ht,hr.1 t ht]

/-- A dual-positive difference with zero tie pairing must vanish.
Fubini identifies each weighted quadratic moment with the integral
of its tail function. Positivity and continuity force equality of all
tails, and polarization recovers the matrix. -/
theorem strict_tie (hp : QInf p) (hr : QInf r) (h : dualLE p r) (hne : p ≠ r) :
    tie p < tie r := by
  rw [mass_sum hp, mass_sum hr]
  have hmono := mass_mono hp hr h
  have hle : ∀ i ∈ Finset.univ, mass p (unit i) ≤ mass r (unit i) := fun i _ => hmono _
  refine (Finset.sum_le_sum hle).lt_of_ne ?_
  intro he
  have hdiag (i : Fin k) := (Finset.sum_eq_sum_iff_of_le hle).mp he i (Finset.mem_univ i)
  have hsum (i j : Fin k) : mass p (unit i + unit j) = mass r (unit i + unit j) := by
    apply le_antisymm (hmono _)
    linarith only [parallelogram hp (unit i) (unit j),parallelogram hr (unit i) (unit j),
      hdiag i, hdiag j,hmono (unit i - unit j)]
  have hij (i j : Fin k) : ∀ᵐ t ∂dt, p t i j = r t i j := by
    filter_upwards [proj_equal hp hr h _ (hdiag i),proj_equal hp hr h _ (hdiag j),
      proj_equal hp hr h _ (hsum i j)] with t ha hb hc
    unfold proj unit at ha hb hc
    rw [recover_entry (p t) (psd_all hp.1.1.1 t).1 i j,
      recover_entry (r t) (psd_all hr.1.1.1 t).1 i j]
    dsimp only
    rw [ha,hb,hc]
  have hall : ∀ᵐ t ∂dt, ∀ i j, p t i j = r t i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hij i)
  exact hne (canonical hp.1.1.1 hr.1.1.1 (hall.mono fun _ ht => Matrix.ext ht))

end PathCone

end SpinGlass.Vector.Proofs
