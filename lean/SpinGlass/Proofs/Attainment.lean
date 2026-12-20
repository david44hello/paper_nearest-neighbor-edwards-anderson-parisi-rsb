-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Vector
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import SpinGlass.Proofs.Gradients
public import Mathlib.Topology.Order.IsLUB
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs
variable {k : ℕ}

variable {F : Flow k} {ν : Law k} {p r y : Path k}

/-- Every inner problem is tested by a common lower bound. This convention
avoids assigning a finite real value to an unbounded infimum. -/
def Best (F : Flow k) (ν : Law k) (p : Path k) :=
  Box (secondLaw ν) p ∧ ∀ z, Q2 z → F.solution ν ≤ F.pay ν p z

private theorem extend_bound (s : Selection F ν) (hp : QInf p) {b : ℝ}
    (hb : ∀ z, QInf z → b ≤ F.pay ν p z) :
    ∀ z, Q2 z → b ≤ F.pay ν p z := by
  intro z hz
  obtain ⟨u,hu,hl⟩ := s.density p hp z hz
  exact ge_of_tendsto' hl fun i => hb (u i) (hu i)

/-- Outside the matrix box a single rank-one direction drives the
inner payoff arbitrarily far down. -/
private theorem box_of_bound (C : ConeFacts k) (s : Selection F ν) (hp : QInf p) {b : ℝ}
    (hb : ∀ z, Q2 z → b ≤ F.pay ν p z) : Box (secondLaw ν) p := by
  by_contra hn
  obtain ⟨z,hz,B,hB,hu⟩ := s.rankOne p hp hn
  let M := F.φ ν 0 + pair F.q p + F.t * F.H p - b
  have hex : ∃ a : ℝ, 0 < a ∧ M < a * (pair z p - B) := by
    obtain ⟨a,ha⟩ := exists_gt (max 0 (M / (pair z p - B)))
    exact ⟨a, (max_lt_iff.mp ha).1, (div_lt_iff₀ (sub_pos.mpr hB)).mp (max_lt_iff.mp ha).2⟩
  obtain ⟨a,ha,hab⟩ := hex
  have haz := C.scale z hz a ha.le
  obtain ⟨hg,hs⟩ := gradient_data s haz
  have h0 := (hs _ C.zero).1
  have hzero : pair 0 (F.g ν (a • z)) = 0 := by
    simpa using C.scalePair z _ hz hg.1 0
  rw [hzero, C.scalePair z _ hz hg.1 a] at h0
  have hl := hb _ haz
  unfold Flow.pay at hl
  rw [C.scalePair z p hz hp a] at hl
  dsimp only [M] at hab
  linarith only [hab, h0, hl, mul_le_mul_of_nonneg_left (hu _ hg) ha.le]

private theorem best_exists (e : Evolution F) (hν : supported F.μ ν) (s : Selection F ν) :
    ∃ p, Best F ν p := by
  have hsup : IsLUB (lowerSet F ν QInf QInf) (F.solution ν) := fixed_law F e ν hν
  obtain ⟨b,_,_,hlim,hb⟩ := hsup.exists_seq_monotone_tendsto hsup.nonempty
  have hup : ∀ i, ∃ p, Box (secondLaw ν) p ∧ ∀ z, Q2 z → b i ≤ F.pay ν p z := by
    intro i
    obtain ⟨p,hp,hb'⟩ := hb i
    have hl := extend_bound s hp hb'
    exact ⟨p, box_of_bound e.cone s hp hl, hl⟩
  choose u hu hbu using hup
  obtain ⟨p,hp,σ,hσ,_,hpay⟩ := s.compact u hu
  refine ⟨p,hp,fun z hz => ?_⟩
  exact le_of_tendsto_of_tendsto' (hlim.comp hσ.tendsto_atTop) (hpay z hz)
    (fun i => hbu (σ i) z hz)

private def tieSet (F : Flow k) (ν : Law k) := {a : ℝ | ∃ p, Best F ν p ∧ tie p = a}

private theorem tie_bounded (s : Selection F ν) : BddAbove (tieSet F ν) := by
  by_contra hn
  have hu : ∀ n : ℕ, ∃ p, Best F ν p ∧ (n:ℝ) < tie p := by
    intro n
    obtain ⟨a,⟨p,hp,rfl⟩,ha⟩ := not_bddAbove_iff.mp hn n
    exact ⟨p,hp,ha⟩
  choose u hbox hbig using hu
  obtain ⟨p,_,σ,hσ,ht,_⟩ := s.compact u (fun i => (hbox i).1)
  obtain ⟨M,hM⟩ := ht.bddAbove_range
  obtain ⟨n,hn⟩ := exists_nat_gt M
  have hle : (n:ℝ) ≤ (σ n:ℝ) := Nat.cast_le.mpr (hσ.id_le n)
  exact (not_lt_of_ge (hM (mem_range_self n))) (hn.trans_le hle |>.trans (hbig (σ n)))

/-- The level set of the best common bound is sequentially closed
inside the compact box. Take a maximizer of the tie functional on it. -/
theorem choose_best (e : Evolution F) (hν : supported F.μ ν) (s : Selection F ν) :
    ∃ p, Best F ν p ∧ ∀ r, Best F ν r → tie r ≤ tie p := by
  obtain ⟨r,hr⟩ := best_exists e hν s
  have hn : (tieSet F ν).Nonempty := ⟨tie r,r,hr,rfl⟩
  have hb := tie_bounded s
  obtain ⟨v,_,hv,hm⟩ := exists_seq_tendsto_sSup hn hb
  change ∀ i, ∃ p, Best F ν p ∧ tie p = v i at hm
  choose u hu heq using hm
  obtain ⟨p,hp,σ,hσ,ht,hpay⟩ := s.compact u (fun i => (hu i).1)
  have he : tie p = sSup (tieSet F ν) :=
    tendsto_nhds_unique_of_eventuallyEq ht (hv.comp hσ.tendsto_atTop)
      (Eventually.of_forall fun i => heq (σ i))
  refine ⟨p,⟨hp, fun z hz => ?_⟩,fun w hw => ?_⟩
  · exact ge_of_tendsto' (hpay z hz) fun i => (hu (σ i)).2 z hz
  · rw [he]
    exact le_csSup hb ⟨w,hw,rfl⟩

end SpinGlass.Vector.Proofs
