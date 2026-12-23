-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapVal

/-! Repeated exponents and exponents equal to one can be removed. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

theorem compress {a p : ℝ} (ha : 0 ≤ a) {U : Levels} (hU : Weak a p U) : ∃ l : Levels,
    Ok (a - 1) p l ∧ (∀ e ∈ l, a ≤ e.1) ∧
    (∀ x, val p U x = val p l x + (top p U - top p l) / 2) ∧
    ∀ s < 1, levelAt p U s = levelAt p l s := by
  induction U generalizing a p with
  | nil => exact ⟨[], trivial, by simp, fun x => by simp [val, top], fun _ _ => rfl⟩
  | cons e U ih =>
    obtain ⟨m, q⟩ := e
    obtain ⟨h1, h2, h3, h4⟩ := hU
    have hm : 0 ≤ m := ha.trans h1
    obtain ⟨l', hl', hexp, hval, hlev⟩ := ih hm h4
    have hnn : ∀ e ∈ l', 0 ≤ e.1 := fun e he => hm.trans (hexp e he)
    have hvl : Lip1 (val q l') := val_lip hnn q
    -- the value before the first step
    have hU : ∀ x, val p ((m, q) :: U) x =
        hopf m (q - p) (val q l') x + (top q U - top q l') / 2 := fun x => by
      have h5 : val q U = fun y => val q l' y + (top q U - top q l') / 2 := funext hval
      rw [val, h5, hopf_add_const m _ hvl]
    rcases h2.lt_or_eq with hm1 | hm1
    · cases l' with
      | nil =>
        refine ⟨[(m, q)], ⟨by linarith, hm1, h3, trivial⟩, by simpa using h1, fun x => ?_,
          fun s hs => ?_⟩
        · rw [hU x]; rfl
        · simp only [levelAt, hlev s hs]
      | cons e' l'' =>
        obtain ⟨m', q'⟩ := e'
        obtain ⟨h5, h6, h7, h8⟩ := hl'
        have h9 : m ≤ m' := hexp (m', q') (by simp)
        rcases h9.lt_or_eq with h10 | h10
        · refine ⟨(m, q) :: (m', q') :: l'', ⟨by linarith, hm1, h3, h10, h6, h7, h8⟩,
            fun e he => ?_, fun x => ?_, fun s hs => ?_⟩
          · rcases List.mem_cons.mp he with h11 | h11
            · rw [h11]; exact h1
            · exact h1.trans (hexp e h11)
          · rw [hU x]; rfl
          · rw [levelAt, hlev s hs]; rfl
        · subst h10
          have hnn' : ∀ e ∈ l'', 0 ≤ e.1 := fun e he => hnn e (by simp [he])
          refine ⟨(m, q') :: l'', ⟨by linarith, hm1, h3.trans h7, h8⟩, fun e he => ?_,
            fun x => ?_, fun s hs => ?_⟩
          · rcases List.mem_cons.mp he with h11 | h11
            · rw [h11]; exact h1
            · exact h1.trans (hexp e (by simp [h11]))
          · rw [hU x, val, val, hopf_hopf hm (by linarith) (by linarith) (val_lip hnn' q')]
            simp only [top]
            congr 2; ring_nf
          · have h12 := hlev s hs
            simp only [levelAt] at h12 ⊢
            split_ifs with h13
            · rfl
            · rw [h12, ite_eq_right h13]
    · have hnil : l' = [] := by
        cases l' with
        | nil => rfl
        | cons e' l'' =>
          have := hexp e' (by simp)
          linarith [hl'.2.1]
      subst hnil
      refine ⟨[], trivial, by simp, fun x => ?_, fun s hs => ?_⟩
      · rw [hU x, hm1]
        simp only [val, top]
        rw [hopf_one_lcosh (by linarith)]
        ring
      · simp only [levelAt, hm1, ite_eq_left hs]

end SpinGlass.Gap
