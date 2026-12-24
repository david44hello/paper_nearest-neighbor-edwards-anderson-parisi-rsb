-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfMaxBox
public import SpinGlass.Proofs.HopfHelly
public import SpinGlass.Proofs.HopfEnergy

/-! The Hopf value is attained, with the largest time-weighted trace. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

private lemma real_bddAbove_of_subseq_upper {S : Set ℝ}
    (h : ∀ u : ℕ → ℝ, (∀ n, u n ∈ S) →
      ∃ (σ : ℕ → ℕ) (b : ℕ → ℝ) (L : ℝ),
        StrictMono σ ∧ Tendsto b atTop (𝓝 L) ∧ ∀ n, u (σ n) ≤ b n) :
    BddAbove S := by
  classical
  by_contra hS
  have hex : ∀ n : ℕ, ∃ a : ℝ, a ∈ S ∧ (n : ℝ) < a := by
    intro n
    by_contra! hn
    apply hS
    refine ⟨(n : ℝ), ?_⟩
    intro a ha
    exact hn a ha
  choose u hu hlarge using hex
  obtain ⟨σ, b, L, hσ, hb, hub⟩ := h u hu
  have hupper : ∀ᶠ n : ℕ in atTop, b n < L + 1 :=
    hb.eventually (isOpen_Iio.mem_nhds (lt_add_one L))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hupper
  obtain ⟨M, hM⟩ := exists_nat_gt (L + 1)
  have hσid : ∀ n, n ≤ σ n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        exact Nat.succ_le_of_lt
          (lt_of_le_of_lt ih (hσ (Nat.lt_succ_self n)))
  have hindexNat : M ≤ σ (max N M) :=
    le_trans (le_max_right N M) (hσid (max N M))
  have hindex : (M : ℝ) ≤ (σ (max N M) : ℝ) := by
    exact_mod_cast hindexNat
  have h₁ := hlarge (σ (max N M))
  have h₂ := hub (max N M)
  have h₃ := hN (max N M) (le_max_left N M)
  linarith

private lemma real_sup_sequence {S : Set ℝ}
    (hne : S.Nonempty) (hbd : BddAbove S) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ S) ∧
      Tendsto u atTop (𝓝 (sSup S)) := by
  classical
  have hex : ∀ n : ℕ, ∃ a : ℝ,
      a ∈ S ∧ sSup S - 1 / ((n : ℝ) + 1) < a := by
    intro n
    by_contra! hn
    have hle : sSup S ≤ sSup S - 1 / ((n : ℝ) + 1) :=
      csSup_le hne hn
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose u hu hnear using hex
  refine ⟨u, hu, Metric.tendsto_atTop.2 ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  have hnR : (N : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hNε : 1 < (N : ℝ) * ε :=
    (div_lt_iff₀ hε).1 hN
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hsmall : 1 / ((n : ℝ) + 1) < ε := by
    apply (div_lt_iff₀ hden).2
    nlinarith [mul_le_mul_of_nonneg_right hnR (le_of_lt hε)]
  have hule : u n ≤ sSup S := le_csSup hbd (hu n)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hule)]
  linarith [hnear n]

private lemma real_maximum_of_seq_closed {S : Set ℝ}
    (hne : S.Nonempty) (hbd : BddAbove S)
    (hclosed : ∀ (u : ℕ → ℝ) (V : ℝ),
      (∀ n, u n ∈ S) → Tendsto u atTop (𝓝 V) → V ∈ S) :
    ∃ V : ℝ, IsGreatest S V := by
  obtain ⟨u, hu, hlim⟩ := real_sup_sequence hne hbd
  refine ⟨sSup S, hclosed u (sSup S) hu hlim, ?_⟩
  intro a ha
  exact le_csSup hbd ha

private lemma ereal_iInf_le_of_lower_bounds {α : Type*} [Nonempty α]
    (f : α → ℝ) (V : ℝ)
    (h : ∀ W : ℝ, (∀ a, W ≤ f a) → W ≤ V) :
    (⨅ a, (f a : EReal)) ≤ (V : EReal) := by
  generalize hI : (⨅ a, (f a : EReal)) = I
  induction I using EReal.rec with
  | bot =>
      exact bot_le
  | coe W =>
      have hlower : ∀ a, W ≤ f a := by
        intro a
        have hle : (W : EReal) ≤ (f a : EReal) := by
          rw [← hI]
          exact iInf_le _ a
        exact_mod_cast hle
      exact_mod_cast h W hlower
  | top =>
      obtain ⟨a⟩ := ‹Nonempty α›
      have hle : (⊤ : EReal) ≤ (f a : EReal) := by
        rw [← hI]
        exact iInf_le _ a
      simpa using hle

private lemma trialValue_tendsto_ae
    {ξ : Mat k → ℝ} {ν : Measure (Vec k)} {t : ℝ} {q : Path k}
    (hξ : XiGood ξ) (hq : Q2 q)
    {p : ℕ → Path k} {p' : Path k} {B : ℝ}
    (hp : ∀ n, L2P (p n))
    (hB : ∀ n, ∀ s ∈ unitTime, frob (p n s) ≤ B)
    (hlim : ∀ᵐ s ∂volume.restrict unitTime,
      Tendsto (fun n => p n s) atTop (𝓝 (p' s)))
    (y : Path k) (hy : Q2 y) :
    Tendsto (fun n => trialValue ξ ν t q y (p n)) atTop
      (𝓝 (trialValue ξ ν t q y p')) := by
  have hpair :
      Tendsto (fun n => pair (q - y) (p n)) atTop
        (𝓝 (pair (q - y) p')) := by
    simpa only [pair_comm] using
      (tendsto_pair_of_ae hp hB (hq.l2.sub hy.l2) hlim)
  have henergy := pathEnergy_tendsto hξ hp hB hlim
  have hc :
      Tendsto (fun _ : ℕ => phi ν y) atTop (𝓝 (phi ν y)) :=
    tendsto_const_nhds
  have ht : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) :=
    tendsto_const_nhds
  simpa only [trialValue] using
    (hc.add hpair).add (ht.mul henergy)

private lemma innerGE_compact
    {ξ : Mat k → ℝ} {ν : Measure (Vec k)} {t : ℝ} {q : Path k}
    (hξ : XiGood ξ) (hφ : PhiGood ν) (hq : Q2 q)
    {w : ℕ → ℝ} {p : ℕ → Path k}
    (hp : ∀ n, Qinf (p n))
    (hi : ∀ n, InnerGE ξ ν t q (w n) (p n)) :
    ∃ (σ : ℕ → ℕ) (p' : Path k),
      StrictMono σ ∧ Qinf p' ∧
      (∀ y, Q2 y →
        Tendsto (fun n => trialValue ξ ν t q y (p (σ n))) atTop
          (𝓝 (trialValue ξ ν t q y p'))) ∧
      Tendsto (fun n => pair (p (σ n)) (rampPath k)) atTop
        (𝓝 (pair p' (rampPath k))) := by
  have hD : ∀ n, ∀ s ∈ unitTime,
      (secondMoment ν - p n s).PosSemidef :=
    fun n => innerGE_box hφ hq (hp n) (hi n)
  obtain ⟨σ, p', hσ, hord, hD', hae⟩ :=
    box_compact (fun n => (hp n).ordered) hD
  have hl2 : ∀ n, L2P (p (σ n)) :=
    fun n => (hp (σ n)).l2
  have hB : ∀ n, ∀ s ∈ unitTime,
      frob (p (σ n) s) ≤ (secondMoment ν).trace :=
    fun n => box_bound (hp (σ n)).ordered (hD (σ n))
  refine ⟨σ, p', hσ, box_qinf hord hD', ?_, ?_⟩
  · intro y hy
    exact trialValue_tendsto_ae hξ hq hl2 hB hae y hy
  · exact tendsto_pair_of_ae hl2 hB (ramp_qinf (k := k)).l2 hae

theorem hopf_attained {ξ : Mat k → ℝ} {ν : Measure (Vec k)} (hξ : XiGood ξ) (hφ : PhiGood ν)
    (t : ℝ) {q : Path k} (hq : Q2 q) :
    ∃ (V : ℝ) (p : Path k), hopfValue ξ ν t q = V ∧ Qinf p ∧ InnerGE ξ ν t q V p ∧
      ∀ g, Qinf g → InnerGE ξ ν t q V g → pair g (rampPath k) ≤ pair p (rampPath k) := by
  classical
  let S : Set ℝ :=
    {W | ∃ p : Path k, Qinf p ∧ InnerGE ξ ν t q W p}
  have hSne : S.Nonempty := by
    obtain ⟨p, hord, hbox, hslope⟩ :=
      hφ.slope (0 : Path k) Q2.zero
    have hp : Qinf p := box_qinf hord hbox
    exact ⟨trialValue ξ ν t q 0 p, p, hp,
      innerGE_slope hq Q2.zero hp hslope⟩
  have hSbd : BddAbove S := by
    apply real_bddAbove_of_subseq_upper
    intro u hu
    have hchoose : ∀ n, ∃ p : Path k,
        Qinf p ∧ InnerGE ξ ν t q (u n) p :=
      fun n => hu n
    choose p hp hi using hchoose
    obtain ⟨σ, p', hσ, hp', htrial, hramp⟩ :=
      innerGE_compact hξ hφ hq hp hi
    exact ⟨σ, (fun n => trialValue ξ ν t q 0 (p (σ n))),
      trialValue ξ ν t q 0 p', hσ, htrial 0 Q2.zero,
      fun n => hi (σ n) 0 Q2.zero⟩
  have hSclosed : ∀ (u : ℕ → ℝ) (W : ℝ),
      (∀ n, u n ∈ S) → Tendsto u atTop (𝓝 W) → W ∈ S := by
    intro u W hu hlim
    have hchoose : ∀ n, ∃ p : Path k,
        Qinf p ∧ InnerGE ξ ν t q (u n) p :=
      fun n => hu n
    choose p hp hi using hchoose
    obtain ⟨σ, p', hσ, hp', htrial, hramp⟩ :=
      innerGE_compact hξ hφ hq hp hi
    refine ⟨p', hp', ?_⟩
    intro y hy
    exact le_of_tendsto_of_tendsto
      (hlim.comp hσ.tendsto_atTop) (htrial y hy)
      (Filter.Eventually.of_forall fun n => hi (σ n) y hy)
  obtain ⟨V, hV⟩ := real_maximum_of_seq_closed hSne hSbd hSclosed
  obtain ⟨p₀, hp₀, hi₀⟩ := hV.1
  have hValue : hopfValue ξ ν t q = (V : EReal) := by
    apply le_antisymm
    · unfold hopfValue
      refine iSup_le fun p => ?_
      letI : Nonempty {y : Path k // Qinf y} :=
        ⟨⟨0, Qinf.zero⟩⟩
      change (⨅ y : {y : Path k // Qinf y},
        (trialValue ξ ν t q y.1 p.1 : EReal)) ≤ (V : EReal)
      refine ereal_iInf_le_of_lower_bounds
        (fun y : {y : Path k // Qinf y} =>
          trialValue ξ ν t q y.1 p.1) V ?_
      intro W hW
      have hinner : InnerGE ξ ν t q W p.1 :=
        innerGE_of_qinf hφ hq p.2
          (fun y hy => hW ⟨y, hy⟩)
      exact hV.2 ⟨p.1, p.2, hinner⟩
    · exact innerGE_le_hopf hp₀ hi₀
  let A : Set ℝ :=
    {a | ∃ g : Path k, Qinf g ∧ InnerGE ξ ν t q V g ∧
      pair g (rampPath k) = a}
  have hAne : A.Nonempty :=
    ⟨pair p₀ (rampPath k), p₀, hp₀, hi₀, rfl⟩
  have hAbd : BddAbove A := by
    apply real_bddAbove_of_subseq_upper
    intro u hu
    have hchoose : ∀ n, ∃ g : Path k,
        Qinf g ∧ InnerGE ξ ν t q V g ∧ pair g (rampPath k) = u n :=
      fun n => hu n
    choose g hg hi hpair using hchoose
    obtain ⟨σ, p', hσ, hp', htrial, hramp⟩ :=
      innerGE_compact hξ hφ hq hg hi
    refine ⟨σ, (fun n => pair (g (σ n)) (rampPath k)),
      pair p' (rampPath k), hσ, hramp, ?_⟩
    intro n
    exact le_of_eq (hpair (σ n)).symm
  have hAclosed : ∀ (u : ℕ → ℝ) (W : ℝ),
      (∀ n, u n ∈ A) → Tendsto u atTop (𝓝 W) → W ∈ A := by
    intro u W hu hlim
    have hchoose : ∀ n, ∃ g : Path k,
        Qinf g ∧ InnerGE ξ ν t q V g ∧ pair g (rampPath k) = u n :=
      fun n => hu n
    choose g hg hi hpair using hchoose
    obtain ⟨σ, p', hσ, hp', htrial, hramp⟩ :=
      innerGE_compact hξ hφ hq hg hi
    have hinner : InnerGE ξ ν t q V p' := by
      intro y hy
      exact le_of_tendsto_of_tendsto
        (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => V) atTop (𝓝 V))
        (htrial y hy)
        (Filter.Eventually.of_forall fun n => hi (σ n) y hy)
    have hpairlim :
        Tendsto (fun n => pair (g (σ n)) (rampPath k)) atTop (𝓝 W) := by
      simpa only [Function.comp_def, hpair] using
        (hlim.comp hσ.tendsto_atTop)
    exact ⟨p', hp', hinner, tendsto_nhds_unique hramp hpairlim⟩
  obtain ⟨a, ha⟩ := real_maximum_of_seq_closed hAne hAbd hAclosed
  obtain ⟨p, hp, hi, hpa⟩ := ha.1
  refine ⟨V, p, hValue, hp, hi, ?_⟩
  intro g hg hig
  calc
    pair g (rampPath k) ≤ a := ha.2 ⟨g, hg, hig, rfl⟩
    _ = pair p (rampPath k) := hpa.symm

end SpinGlass
