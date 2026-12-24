-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.FinDefs

/-! The torus is homogeneous. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

private lemma val_add_one_mod_iff {L : ℕ} [NeZero L] (hL : 3 ≤ L) (a b : Fin L) :
    (a.val + 1) % L = b.val ↔ b = a + 1 := by
  have h1 : (1 : Fin L).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro h
    apply Fin.ext
    rw [Fin.val_add, h1, h]
  · intro h
    rw [h, Fin.val_add, h1]

private lemma torusAdj_iff_add {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (p q : Fin d → Fin L) :
    TorusAdj p q ↔
      ∃ i : Fin d, (∀ j, j ≠ i → p j = q j) ∧ (q i = p i + 1 ∨ p i = q i + 1) := by
  simp only [TorusAdj, val_add_one_mod_iff hL]

private lemma torusAdj_iff_single {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (p q : Fin d → Fin L) :
    TorusAdj p q ↔ ∃ i : Fin d, q = p + Pi.single i 1 ∨ q = p - Pi.single i 1 := by
  rw [torusAdj_iff_add hL]
  constructor
  · rintro ⟨i, hne, h1 | h2⟩
    · refine ⟨i, Or.inl ?_⟩
      funext j
      by_cases hji : j = i
      · subst hji; simp [h1]
      · simp [hji, hne j hji]
    · refine ⟨i, Or.inr ?_⟩
      funext j
      by_cases hji : j = i
      · subst hji
        have hq : q j = p j - 1 := by
          calc q j = q j + 1 - 1 := (add_sub_cancel_right _ _).symm
            _ = p j - 1 := by rw [← h2]
        simp [hq]
      · simp [hji, hne j hji]
  · rintro ⟨i, rfl | rfl⟩
    · refine ⟨i, fun j hji => by simp [hji], Or.inl (by simp)⟩
    · refine ⟨i, fun j hji => by simp [hji], Or.inr (by simp)⟩

private def PreservesAdj {d L : ℕ} (Φ : Equiv.Perm (Fin d → Fin L)) : Prop :=
  ∀ p q, TorusAdj (Φ p) (Φ q) ↔ TorusAdj p q

private lemma preservesAdj_trans {d L : ℕ} {Φ₁ Φ₂ : Equiv.Perm (Fin d → Fin L)}
    (h₁ : PreservesAdj Φ₁) (h₂ : PreservesAdj Φ₂) : PreservesAdj (Φ₁.trans Φ₂) := by
  intro p q
  exact (h₂ _ _).trans (h₁ _ _)

private lemma preservesAdj_symm {d L : ℕ} {Φ : Equiv.Perm (Fin d → Fin L)}
    (h : PreservesAdj Φ) : PreservesAdj Φ.symm := by
  intro p q
  have := h (Φ.symm p) (Φ.symm q)
  simpa using this.symm

private def torusCoords {d L : ℕ} (hd : 0 < d) (hL : 3 ≤ L) :
    Site (torus d L hd hL) ≃ (Fin d → Fin L) :=
  coords d L

private def liftPerm {d L : ℕ} (hd : 0 < d) (hL : 3 ≤ L) (Φ : Equiv.Perm (Fin d → Fin L)) :
    Equiv.Perm (Site (torus d L hd hL)) :=
  (torusCoords hd hL).trans (Φ.trans (torusCoords hd hL).symm)

private lemma liftPerm_apply {d L : ℕ} (hd : 0 < d) (hL : 3 ≤ L)
    (Φ : Equiv.Perm (Fin d → Fin L)) (x : Site (torus d L hd hL)) :
    liftPerm hd hL Φ x = (torusCoords hd hL).symm (Φ (torusCoords hd hL x)) := rfl

private lemma liftPerm_isAut {d L : ℕ} (hd : 0 < d) (hL : 3 ≤ L)
    (Φ : Equiv.Perm (Fin d → Fin L)) (hΦ : PreservesAdj Φ) :
    IsAut (torus d L hd hL) (liftPerm hd hL Φ) := by
  intro x y
  have heq : TorusAdj (coords d L (liftPerm hd hL Φ x)) (coords d L (liftPerm hd hL Φ y)) ↔
      TorusAdj (coords d L x) (coords d L y) := by
    change TorusAdj (torusCoords hd hL (liftPerm hd hL Φ x))
        (torusCoords hd hL (liftPerm hd hL Φ y)) ↔
      TorusAdj (torusCoords hd hL x) (torusCoords hd hL y)
    rw [liftPerm_apply, liftPerm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hΦ _ _
  dsimp only [torus]
  by_cases h : TorusAdj (coords d L x) (coords d L y)
  · exact (if_pos (heq.mpr h)).trans (if_pos h).symm
  · exact (if_neg (mt heq.mp h)).trans (if_neg h).symm

private def transPerm {d L : ℕ} [NeZero L] (v : Fin d → Fin L) : Equiv.Perm (Fin d → Fin L) where
  toFun p := p + v
  invFun p := p - v
  left_inv p := add_sub_cancel_right p v
  right_inv p := sub_add_cancel p v

private lemma transPerm_apply {d L : ℕ} [NeZero L] (v p : Fin d → Fin L) :
    transPerm v p = p + v := rfl

private lemma preservesAdj_transPerm {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (v : Fin d → Fin L) :
    PreservesAdj (transPerm v) := by
  intro p q
  simp only [torusAdj_iff_add hL, transPerm_apply, Pi.add_apply]
  refine exists_congr fun i => and_congr (forall_congr' fun j => imp_congr_right fun _ => ?_) ?_
  · constructor
    · intro h
      calc p j = p j + v j - v j := (add_sub_cancel_right _ _).symm
        _ = q j + v j - v j := by rw [h]
        _ = q j := add_sub_cancel_right _ _
    · intro h
      rw [h]
  · constructor
    · rintro (h | h)
      · left
        calc q i = q i + v i - v i := (add_sub_cancel_right _ _).symm
          _ = p i + v i + 1 - v i := by rw [h]
          _ = p i + 1 := by abel
      · right
        calc p i = p i + v i - v i := (add_sub_cancel_right _ _).symm
          _ = q i + v i + 1 - v i := by rw [h]
          _ = q i + 1 := by abel
    · rintro (h | h)
      · left; rw [h]; abel
      · right; rw [h]; abel

private def coordPerm {d L : ℕ} (τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin d → Fin L) where
  toFun p := p ∘ τ.symm
  invFun p := p ∘ τ
  left_inv p := by funext j; simp
  right_inv p := by funext j; simp

private lemma coordPerm_apply {d L : ℕ} (τ : Equiv.Perm (Fin d)) (p : Fin d → Fin L) :
    coordPerm τ p = p ∘ τ.symm := rfl

private lemma preservesAdj_coordPerm {d L : ℕ} (τ : Equiv.Perm (Fin d)) :
    PreservesAdj (coordPerm (L := L) τ) := by
  intro p q
  constructor
  · rintro ⟨i, hne, hor⟩
    refine ⟨τ.symm i, fun j hj => ?_, hor⟩
    have hτ : τ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
    have := hne (τ j) hτ
    simpa [coordPerm_apply] using this
  · rintro ⟨i, hne, hor⟩
    refine ⟨τ i, fun j hj => ?_, by simpa [coordPerm_apply] using hor⟩
    have hτ : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
    exact hne (τ.symm j) hτ

private lemma coordPerm_swap_single {d L : ℕ} [NeZero L] (i i₀ : Fin d) :
    coordPerm (Equiv.swap i i₀) (Pi.single i (1 : Fin L)) = Pi.single i₀ 1 := by
  funext j
  simp only [coordPerm_apply, Function.comp_apply, Equiv.symm_swap]
  by_cases hj : j = i₀
  · subst hj; simp
  · have hne : Equiv.swap i i₀ j ≠ i := fun heq =>
      hj ((Equiv.swap i i₀).injective (heq.trans (Equiv.swap_apply_right i i₀).symm))
    simp [hj, hne]

private def reflectPerm {d L : ℕ} [NeZero L] (i : Fin d) : Equiv.Perm (Fin d → Fin L) where
  toFun p := Function.update p i (-p i)
  invFun p := Function.update p i (-p i)
  left_inv p := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  right_inv p := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

private lemma reflectPerm_apply {d L : ℕ} [NeZero L] (i : Fin d) (p : Fin d → Fin L) :
    reflectPerm i p = Function.update p i (-p i) := rfl

private lemma preservesAdj_reflectPerm {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (i : Fin d) :
    PreservesAdj (reflectPerm (L := L) i) := by
  have himp : ∀ p q : Fin d → Fin L,
      TorusAdj p q → TorusAdj (reflectPerm i p) (reflectPerm i q) := by
    intro p q h
    rw [torusAdj_iff_add hL] at h ⊢
    rcases h with ⟨k, hne, hor⟩
    refine ⟨k, fun j hjk => ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji; simp [reflectPerm_apply, hne j hjk]
      · simp [reflectPerm_apply, hji, hne j hjk]
    · by_cases hki : k = i
      · subst hki
        have hs : reflectPerm k p k = -p k ∧ reflectPerm k q k = -q k := by
          simp [reflectPerm_apply]
        rcases hor with h1 | h2
        · right; rw [hs.1, hs.2, h1]; abel
        · left; rw [hs.1, hs.2, h2]; abel
      · simpa [reflectPerm_apply, hki] using hor
  intro p q
  refine ⟨fun h => ?_, himp p q⟩
  have hinv : ∀ r : Fin d → Fin L, reflectPerm i (reflectPerm i r) = r :=
    fun r => (reflectPerm i).left_inv r
  have := himp _ _ h
  rwa [hinv, hinv] at this

private lemma torusAdj_of_pos {d L : ℕ} {hd : 0 < d} {hL : 3 ≤ L}
    {u v : Site (torus d L hd hL)} (h : 0 < (torus d L hd hL).S u v) :
    TorusAdj (torusCoords hd hL u) (torusCoords hd hL v) := by
  by_contra hna
  have hna' : ¬ TorusAdj (coords d L u) (coords d L v) := hna
  dsimp only [torus] at h
  rw [if_neg hna'] at h
  exact lt_irrefl 0 h

private lemma exists_perm_to_std_edge {d L : ℕ} [NeZero L] (hd : 0 < d) (hL : 3 ≤ L)
    {p q : Fin d → Fin L} (h : TorusAdj p q) :
    ∃ Ψ : Equiv.Perm (Fin d → Fin L),
      PreservesAdj Ψ ∧ Ψ p = 0 ∧ Ψ q = Pi.single ⟨0, hd⟩ 1 := by
  let i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨i, hq | hq⟩ := (torusAdj_iff_single hL p q).mp h
  · refine ⟨(transPerm (-p)).trans (coordPerm (Equiv.swap i i₀)),
      preservesAdj_trans (preservesAdj_transPerm hL (-p)) (preservesAdj_coordPerm (L := L) _),
      ?_, ?_⟩
    · simp only [Equiv.trans_apply, transPerm_apply]
      have h0 : p + -p = 0 := by abel
      rw [h0]
      funext j; rfl
    · simp only [Equiv.trans_apply, transPerm_apply, hq]
      have hs : p + Pi.single i (1 : Fin L) + -p = Pi.single i 1 := by abel
      rw [hs]
      exact coordPerm_swap_single i i₀
  · refine ⟨((transPerm (-p)).trans (coordPerm (Equiv.swap i i₀))).trans (reflectPerm i₀),
      preservesAdj_trans
        (preservesAdj_trans (preservesAdj_transPerm hL (-p)) (preservesAdj_coordPerm (L := L) _))
        (preservesAdj_reflectPerm (L := L) hL i₀), ?_, ?_⟩
    · simp only [Equiv.trans_apply, transPerm_apply]
      have h0 : p + -p = 0 := by abel
      have hc : coordPerm (Equiv.swap i i₀) (0 : Fin d → Fin L) = 0 := by funext j; rfl
      rw [h0, hc]
      funext j
      by_cases hj : j = i₀
      · subst hj; simp [reflectPerm_apply]
      · simp [reflectPerm_apply, hj]
    · simp only [Equiv.trans_apply, transPerm_apply, hq]
      have hs : p - Pi.single i (1 : Fin L) + -p = -Pi.single i 1 := by abel
      have hneg : coordPerm (Equiv.swap i i₀) (-Pi.single i (1 : Fin L)) = -Pi.single i₀ 1 := by
        calc coordPerm (Equiv.swap i i₀) (-Pi.single i (1 : Fin L))
            = -coordPerm (Equiv.swap i i₀) (Pi.single i (1 : Fin L)) := by funext j; rfl
          _ = -Pi.single i₀ 1 := congrArg Neg.neg (coordPerm_swap_single i i₀)
      rw [hs, hneg]
      change reflectPerm i₀ (-Pi.single i₀ (1 : Fin L)) = Pi.single i₀ 1
      funext j
      by_cases hj : j = i₀
      · subst hj; simp [reflectPerm_apply]
      · simp [reflectPerm_apply, hj]

theorem torus_homogeneous (d L : ℕ) (hd : 0 < d) (hL : 3 ≤ L) : Homogeneous (torus d L hd hL) := by
  haveI : NeZero L := ⟨by omega⟩
  constructor
  · intro u v
    refine ⟨liftPerm hd hL (transPerm (torusCoords hd hL v - torusCoords hd hL u)),
      liftPerm_isAut hd hL _ (preservesAdj_transPerm hL _), ?_⟩
    rw [liftPerm_apply, transPerm_apply]
    have hadd : torusCoords hd hL u + (torusCoords hd hL v - torusCoords hd hL u) =
        torusCoords hd hL v := by abel
    rw [hadd, Equiv.symm_apply_apply]
  · intro u v u' v' huv huv'
    obtain ⟨Ψ₁, hΨ₁, hp₁, hq₁⟩ := exists_perm_to_std_edge hd hL (torusAdj_of_pos huv)
    obtain ⟨Ψ₂, hΨ₂, hp₂, hq₂⟩ := exists_perm_to_std_edge hd hL (torusAdj_of_pos huv')
    refine ⟨liftPerm hd hL (Ψ₁.trans Ψ₂.symm),
      liftPerm_isAut hd hL _ (preservesAdj_trans hΨ₁ (preservesAdj_symm hΨ₂)), ?_, ?_⟩
    · rw [liftPerm_apply, Equiv.trans_apply, hp₁, ← hp₂, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
    · rw [liftPerm_apply, Equiv.trans_apply, hq₁, ← hq₂, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]

theorem torus_diffuse (d L : ℕ → ℕ) (hd : ∀ m, 0 < d m) (hL : ∀ m, 3 ≤ L m)
    (h : Tendsto d atTop atTop) : diffuse fun m => torus (d m) (L m) (hd m) (hL m) := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / (2 * ε))
  filter_upwards [tendsto_atTop.mp h M] with m hm
  have hdm : (0 : ℝ) < (d m : ℝ) := Nat.cast_pos.mpr (hd m)
  have hbound : 1 / (2 * (d m : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d m : ℝ))]
    have hM' : 1 / (2 * ε) ≤ (d m : ℝ) := hM.trans (Nat.cast_le.mpr hm)
    have h1 : 1 ≤ (d m : ℝ) * (2 * ε) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hM'
    calc (1 : ℝ) ≤ (d m : ℝ) * (2 * ε) := h1
      _ = ε * (2 * (d m : ℝ)) := by ring
  intro x y
  refine le_trans ?_ hbound
  dsimp only [torus]
  split_ifs
  · exact le_rfl
  · positivity

end SpinGlass
