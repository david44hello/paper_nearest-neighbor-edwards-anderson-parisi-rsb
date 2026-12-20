-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Tilt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Summing over a deterministic, possibly overlapping cover. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset

namespace SpinGlass

variable {N : Network} {l : ℕ} {β : ℝ}

private theorem exp_average {F : Noise N → ℝ}
    (hf : Integrable F (noiseLaw N)) (he : Integrable (fun g => Real.exp (F g)) (noiseLaw N)) :
    Real.exp (∫ g, F g ∂noiseLaw N) ≤ ∫ g, Real.exp (F g) ∂noiseLaw N := by
  let _ := noise_probability N
  let m := ∫ g, F g ∂noiseLaw N
  have h (x : Noise N) : (F x + (1 - m)) * Real.exp m ≤ Real.exp (F x) := by
    have hx := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (F x - m)) (Real.exp_pos m).le
    rw [← Real.exp_add, sub_add_cancel] at hx
    linarith only [hx]
  have hi := integral_mono ((hf.add (integrable_const (1-m))).mul_const (Real.exp m)) he h
  simp only [Pi.add_apply] at hi
  rw [integral_mul_const,integral_add hf (integrable_const _),integral_const,
    probReal_univ, one_smul] at hi
  change (m+(1-m))*Real.exp m ≤ _ at hi
  rw [show m+(1-m) = 1 by ring,one_mul] at hi
  exact hi

private theorem cover_partition (β : ℝ) (N : Network) (V : PairSpin N → ℝ)
    (C : Fin l → Finset (PairSpin N)) (hc : ∀ σ, ∃ i, σ ∈ C i)
    (g : Noise N) : tiltedZ β N V univ g ≤ ∑ i, tiltedZ β N V (C i) g := by
  let w := fun σ : PairSpin N => Real.exp (energy β N g σ.1 + energy β N g σ.2 + N.n*V σ)
  have h (i) : tiltedZ β N V (C i) g = ∑ σ, if σ ∈ C i then w σ else 0 := by
    rw [← sum_filter]
    simp [tiltedZ,w]
  simp_rw [h]
  rw [sum_comm]
  refine sum_le_sum fun σ _ => ?_
  obtain ⟨i,hi⟩ := hc σ
  have hn (j : Fin l) (_ : j ∈ univ) : 0 ≤ if σ ∈ C j then w σ else 0 := by
    unfold w
    split <;> positivity
  simpa only [hi,ite_true,w] using single_le_sum hn (mem_univ i)

private theorem cover_exp (β : ℝ) (N : Network) (V : PairSpin N → ℝ)
    (C : Fin l → Finset (PairSpin N)) (hc : ∀ σ, ∃ i, σ ∈ C i)
    (hn : ∀ i, (C i).Nonempty) (t : ℝ) (ht : 0 < t) (g : Noise N) :
    Real.exp (t * tiltedLog β N V univ g) ≤
      Real.exp (t * Real.log ((l:ℝ)+1)) * ∑ i, Real.exp (t * tiltedLog β N V (C i) g) := by
  obtain ⟨i,_⟩ := hc (fun _ => false,fun _ => false)
  obtain ⟨j,hj,hm⟩ := univ.exists_max_image (fun i => tiltedZ β N V (C i) g) ⟨i,mem_univ _⟩
  have hZ : tiltedZ β N V univ g ≤ ((l:ℝ)+1) * tiltedZ β N V (C j) g := by
    refine (cover_partition β N V C hc g).trans ?_
    refine (sum_le_sum hm).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (tilted_pos β V (hn j) g).le
  have hl := Real.log_le_log (tilted_pos β V univ_nonempty g) hZ
  rw [Real.log_mul (by positivity) (tilted_pos β V (hn j) g).ne'] at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun i => Real.exp (t * tiltedLog β N V (C i) g))
    (fun _ _ => (Real.exp_pos _).le) hj) (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp,← mul_add]
  exact mul_le_mul_of_nonneg_left hl ht.le

private theorem union_bound_nonempty (hβ : 0 ≤ β) (hg : GaussianMgf N) (V : PairSpin N → ℝ)
    (C : Fin l → Finset (PairSpin N)) (hc : ∀ σ, ∃ i, σ ∈ C i)
    (hn : ∀ i, (C i).Nonempty) {B : ℝ} (hp : ∀ i, tiltedPressure β N V (C i) ≤ B)
    (t : ℝ) (ht : 0 < t) :
    t * (N.n:ℝ) * (tiltedPressure β N V univ - B) ≤
      (t+1) * Real.log ((l:ℝ)+1) + 2*t^2 * β^2 * N.n := by
  let K := 2 * (β * Real.sqrt N.n)
  have hK : 0 ≤ K := by unfold K; positivity
  let Y := fun (i : Fin l) (g : Noise N) => Real.exp (t * tiltedLog β N V (C i) g)
  let R := t*(B*N.n) + t^2*K^2/2
  let M := Real.log ((l:ℝ)+1)
  have hn' : (0:ℝ) < N.n := Nat.cast_pos.mpr N.positive
  have hall := hg _ _ hK (tilted_lip hβ V (A := univ) univ_nonempty)
  have hmoment (i) := (hg _ _ hK (tilted_lip hβ V (hn i))).2 t ht
  have hi (i) (_ : i ∈ univ) : Integrable (Y i) (noiseLaw N) := (hmoment i).1
  have hsum (i : Fin l) : (∫ g, Y i g ∂noiseLaw N) ≤ Real.exp R := by
    have hh := (div_le_iff₀ hn').mp (hp i)
    exact (hmoment i).2.trans (Real.exp_le_exp.mpr
      (add_le_add_left (mul_le_mul_of_nonneg_left hh ht.le) _))
  have hlow := exp_average (hall.1.const_mul t) (hall.2 t ht).1
  have hmid := integral_mono (hall.2 t ht).1
    ((integrable_finsetSum _ hi).const_mul (Real.exp (t*M))) (cover_exp β N V C hc hn t ht)
  rw [integral_const_mul] at hlow
  rw [integral_const_mul,integral_finsetSum _ hi] at hmid
  have hhigh : (∑ i, ∫ g, Y i g ∂noiseLaw N) ≤ Real.exp (M+R) := by
    refine (sum_le_sum fun i _ => hsum i).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Real.exp_add M R]
    unfold M
    rw [Real.exp_log (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hfinal := hlow.trans (hmid.trans (mul_le_mul_of_nonneg_left hhigh (Real.exp_pos _).le))
  rw [← Real.exp_add,Real.exp_le_exp] at hfinal
  have hvalue : (∫ g, tiltedLog β N V univ g ∂noiseLaw N) = tiltedPressure β N V univ * N.n :=
    (div_mul_cancel₀ _ hn'.ne').symm
  unfold R K M at hfinal
  rw [hvalue,mul_pow (2:ℝ),mul_pow β,Real.sq_sqrt hn'.le] at hfinal
  linarith only [hfinal]

theorem tilted_union (hβ : 0 ≤ β) (hg : GaussianMgf N) (V : PairSpin N → ℝ)
    (C : Fin l → Finset (PairSpin N)) (hc : ∀ σ, ∃ i, σ ∈ C i)
    {B : ℝ} (hp : ∀ i, (C i).Nonempty → tiltedPressure β N V (C i) ≤ B)
    (t : ℝ) (ht : 0 < t) :
    t * (N.n:ℝ) * (tiltedPressure β N V univ - B) ≤
      (t+1) * Real.log ((l:ℝ)+1) + 2*t^2 * β^2 * N.n := by
  classical
  obtain ⟨i,hi⟩ := hc (fun _ => false,fun _ => false)
  let D := fun j => if (C j).Nonempty then C j else C i
  have hn : (C i).Nonempty := ⟨_,hi⟩
  apply union_bound_nonempty hβ hg V D _ _ _ t ht
  · intro σ
    obtain ⟨j,hj⟩ := hc σ
    exact ⟨j,by simpa [D,show (C j).Nonempty from ⟨σ,hj⟩] using hj⟩
  · intro j
    unfold D
    split <;> assumption
  · intro j
    unfold D
    split
    · exact hp j (by assumption)
    · exact hp i hn

end SpinGlass
