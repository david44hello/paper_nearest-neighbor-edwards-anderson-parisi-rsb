-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RecSite

/-! The recursions along a segment of covariances and fields form a family of tilted laws. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {k L : ℕ}

theorem rotQ_posDef {Q₀ Q₁ : ℕ → Mat k} (h₀ : ∀ m, (Q₀ m).PosDef) (h₁ : ∀ m, (Q₁ m).PosDef)
    (θ : ℝ) (m : ℕ) : (rotQ Q₀ Q₁ θ m).PosDef := by
  unfold rotQ
  by_cases hc : 0 < Real.cos θ ^ 2
  · exact ((h₀ m).smul hc).add_posSemidef ((h₁ m).posSemidef.smul (sq_nonneg (Real.sin θ)))
  · have hc' : Real.cos θ ^ 2 ≤ 0 := not_lt.mp hc
    have hs : 0 < Real.sin θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    rw [add_comm]
    exact ((h₁ m).smul hs).add_posSemidef ((h₀ m).posSemidef.smul (sq_nonneg (Real.cos θ)))

/-- The matrix with the blocks `B l`. Rows belong to the standard coordinates. -/
def blk (B : ℕ → Mat k) (β α : Fin L × Fin k) : ℝ := if β.1 = α.1 then B α.1 α.2 β.2 else 0

theorem blk_gram (B : ℕ → Mat k) (α α' : Fin L × Fin k) :
    ∑ β, blk B β α * blk B β α' =
      if α.1 = α'.1 then (B α.1 * (B α.1).transpose) α.2 α'.2 else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single α.1]
  · split_ifs with h
    · simp [blk, h, Matrix.mul_apply]
    · simp [blk, h]
  · exact fun l _ hl => Finset.sum_eq_zero fun j _ => by simp [blk, hl]
  · simp

theorem blk_inv {B : ℕ → Mat k} (hB : ∀ l, IsUnit (B l)) (γ β : Fin L × Fin k) :
    ∑ α, blk B γ α * blk (fun l => (B l)⁻¹) α β = if γ = β then 1 else 0 := by
  obtain ⟨l, j⟩ := γ
  obtain ⟨l', j'⟩ := β
  rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
  · by_cases hl : l = l'
    · subst hl
      have h1 : (B l)⁻¹ * B l = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hB l))
      have h2 : ∑ i, blk B (l, j) (l, i) * blk (fun l => (B l)⁻¹) (l, i) (l, j') =
          ((B l)⁻¹ * B l) j' j := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun i _ => by simp [blk, mul_comm]
      rw [h2, h1, Matrix.one_apply]
      simp [eq_comm]
    · simp [blk, hl]
  · exact fun m _ hm => Finset.sum_eq_zero fun i _ => by simp [blk, Ne.symm hm]
  · simp

theorem root_isUnit {Q : Mat k} (hQ : Q.PosDef) : IsUnit (root Q) := by
  have h : IsUnit (root Q * (root Q).transpose) := by
    rw [root_mul_transpose hQ.posSemidef]
    exact hQ.isUnit
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at h
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_of_mul_isUnit_left h

/-- The position after `m` increments `z`. -/
def pos (m : ℕ) (z : Fin L × Fin k → ℝ) : Fin k → ℝ :=
  fun i => ∑ l : Fin L, if (l : ℕ) < m then z (l, i) else 0

/-- The level `m` at the parameter `x none` and the position of the increments. -/
def rotF (ν : FiniteLaw k) (L : ℕ) (a : ℕ → ℝ) (Q₀ Q₁ : ℕ → Mat k) (h η : Vec k → ℝ) (m : ℕ)
    (x : Option (Fin k) → ℝ) : ℝ :=
  stage a (rotQ Q₀ Q₁ (x none)) (ν.terminal (rotH h η (x none))) L m
    (WithLp.toLp 2 fun i => x (some i))

/-- The log density of the prefix `i` at the parameter `x none`. -/
def rotG (ν : FiniteLaw k) (L : ℕ) (a : ℕ → ℝ) (Q₀ Q₁ : ℕ → Mat k) (h η : Vec k → ℝ) (i : ℕ)
    (x : Option (Fin L × Fin k) → ℝ) : ℝ :=
  a i * rotF ν L a Q₀ Q₁ h η (i + 1) (pt (x none) (pos (i + 1) fun α => x (some α))) -
    ∑ l ∈ Finset.range i, (a (l + 1) - a l) *
      rotF ν L a Q₀ Q₁ h η (l + 1) (pt (x none) (pos (l + 1) fun α => x (some α))) -
    a 0 * rotF ν L a Q₀ Q₁ h η 0 (pt (x none) 0)

/-- The direction `B⁻¹ (Q₁ - Q₀) B⁻ᵀ` in standard coordinates. -/
def rotA (Q₀ Q₁ : ℕ → Mat k) (θ : ℝ) (β β' : Fin L × Fin k) : ℝ :=
  if β.1 = β'.1 then ((root (rotQ Q₀ Q₁ θ β.1))⁻¹ * (Q₁ β.1 - Q₀ β.1) *
    ((root (rotQ Q₀ Q₁ θ β.1))⁻¹).transpose) β.2 β'.2 else 0

private lemma mild_sub {ι : Type} [Fintype ι] [DecidableEq ι] {W : Finset ι}
    {f g : (ι → ℝ) → ℝ} (hf : Mild W f) (hg : Mild W g) :
    Mild W (fun y => f y - g y) := by
  have h : (fun y => f y - g y) = (fun y => f y + (-1) * g y) := by
    ext y; ring
  rw [h]
  exact hf.add (hg.const_mul (-1))

private lemma rotF_mild (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times L a)
    {Q₀ Q₁ : ℕ → Mat k} (h₀ : ∀ m, (Q₀ m).PosDef) (h₁ : ∀ m, (Q₁ m).PosDef)
    (h η : Vec k → ℝ) {m : ℕ} (hm : m ≤ L) :
    Mild ∅ (rotF ν L a Q₀ Q₁ h η m) := by
  change Mild ∅ (fun x : Option (Fin k) → ℝ =>
    climb a (rotQ Q₀ Q₁ (x none)) (ν.terminal (rotH h η (x none))) (L - m) m
      (WithLp.toLp 2 fun i => x (some i)))
  exact climb_mild ν h η (fun j => (h₀ j).posSemidef) (fun j => (h₁ j).posSemidef)
    (L - m) m fun j _ hj => ha.pos_all j (by omega)

private lemma rotF_pos_mild (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times L a)
    {Q₀ Q₁ : ℕ → Mat k} (h₀ : ∀ m, (Q₀ m).PosDef) (h₁ : ∀ m, (Q₁ m).PosDef)
    (h η : Vec k → ℝ) {m : ℕ} (hm : m ≤ L) :
    Mild (∅ : Finset (Option (Fin L × Fin k))) (fun x : Option (Fin L × Fin k) → ℝ =>
      rotF ν L a Q₀ Q₁ h η m (pt (x none) (pos m fun α => x (some α)))) := by
  have hF := rotF_mild ν ha h₀ h₁ h η hm
  have hl : ∀ o : Option (Fin k),
      Mild (∅ : Finset (Option (Fin L × Fin k)))
        (fun x : Option (Fin L × Fin k) → ℝ => pt (x none) (pos m fun α => x (some α)) o) := by
    rintro (_ | i)
    · exact mild_coord none
    · change Mild ∅ (fun x : Option (Fin L × Fin k) → ℝ =>
        ∑ l : Fin L, if (l : ℕ) < m then x (some (l, i)) else 0)
      refine Mild.sum Finset.univ fun l _ => ?_
      by_cases hlm : (l : ℕ) < m
      · simp only [if_pos hlm]
        exact mild_coord (some (l, i))
      · simp only [if_neg hlm]
        exact mild_const 0
  exact hF.comp hl

private lemma rotF_zero_mild (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times L a)
    {Q₀ Q₁ : ℕ → Mat k} (h₀ : ∀ m, (Q₀ m).PosDef) (h₁ : ∀ m, (Q₁ m).PosDef)
    (h η : Vec k → ℝ) :
    Mild (∅ : Finset (Option (Fin L × Fin k))) (fun x : Option (Fin L × Fin k) → ℝ =>
      rotF ν L a Q₀ Q₁ h η 0 (pt (x none) 0)) := by
  have hF := rotF_mild ν ha h₀ h₁ h η (Nat.zero_le L)
  have hl : ∀ o : Option (Fin k),
      Mild (∅ : Finset (Option (Fin L × Fin k)))
        (fun x : Option (Fin L × Fin k) → ℝ => pt (x none) 0 o) := by
    rintro (_ | i)
    · exact mild_coord none
    · exact mild_const 0
  exact hF.comp hl

section
variable (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times L a) {Q₀ Q₁ : ℕ → Mat k}
  (h₀ : ∀ m, (Q₀ m).PosDef) (h₁ : ∀ m, (Q₁ m).PosDef) (h η : Vec k → ℝ)

/-- The tower at the parameter `θ`. -/
def rotTower (θ : ℝ) : Tower ν L :=
  siteTower ν ha (fun m => (rotQ_posDef h₀ h₁ θ m).posSemidef) (rotH h η θ)

include ha h₀ h₁ in
theorem rotG_mild {i : ℕ} (hi : i < L) : Mild ∅ (rotG ν L a Q₀ Q₁ h η i) := by
  unfold rotG
  refine mild_sub (mild_sub ?_ ?_) ?_
  · exact (rotF_pos_mild ν ha h₀ h₁ h η (by omega)).const_mul (a i)
  · refine Mild.sum (Finset.range i) fun l hl => ?_
    have hl' : l < i := Finset.mem_range.mp hl
    exact (rotF_pos_mild ν ha h₀ h₁ h η (by omega)).const_mul (a (l + 1) - a l)
  · exact (rotF_zero_mild ν ha h₀ h₁ h η).const_mul (a 0)

include ha h₀ h₁ in
theorem rot_value_mild : Mild ∅ (fun x : Option (Fin L × Fin k) → ℝ =>
    rotF ν L a Q₀ Q₁ h η 0 (pt (x none) 0)) :=
  rotF_zero_mild ν ha h₀ h₁ h η

theorem rot_g_eq (θ : ℝ) (i : ℕ) (y : Fin L × Fin k → ℝ) :
    (rotTower ν ha h₀ h₁ h η θ).g i y = rotG ν L a Q₀ Q₁ h η i
      (pt θ (affine (blk fun l => root (rotQ Q₀ Q₁ θ l)) 0 y)) := by
  have hS : ∀ m, (rotTower ν ha h₀ h₁ h η θ).S m y =
      pos m (affine (blk fun l => root (rotQ Q₀ Q₁ θ l)) 0 y) := by
    intro m
    ext p
    simp only [Tower.S, rotTower, siteTower, pos, affine, Pi.zero_apply, zero_add]
    rw [Fintype.sum_prod_type]
    dsimp only
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hlm : (l : ℕ) < m
    · simp only [if_pos hlm]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
      · exact Finset.sum_congr rfl fun j _ => by simp [blk]
      · exact fun l' _ hl' => Finset.sum_eq_zero fun j _ => by simp [blk, hl']
      · simp
    · simp [hlm]
  unfold Tower.g rotG
  simp only [hS]
  rfl

include h₀ h₁ in
theorem rotA_symm (θ : ℝ) (β β' : Fin L × Fin k) :
    rotA Q₀ Q₁ θ β β' = rotA Q₀ Q₁ θ β' β := by
  unfold rotA
  by_cases h : β.1 = β'.1
  · rw [if_pos h, if_pos h.symm, h]
    have h0T : (Q₀ β'.1).transpose = Q₀ β'.1 := by
      ext i j
      simpa using congrFun (congrFun (h₀ β'.1).isHermitian.eq i) j
    have h1T : (Q₁ β'.1).transpose = Q₁ β'.1 := by
      ext i j
      simpa using congrFun (congrFun (h₁ β'.1).isHermitian.eq i) j
    set B := root (rotQ Q₀ Q₁ θ β'.1)
    have hsymm : (B⁻¹ * (Q₁ β'.1 - Q₀ β'.1) * (B⁻¹).transpose).transpose =
        B⁻¹ * (Q₁ β'.1 - Q₀ β'.1) * (B⁻¹).transpose := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_sub, h0T, h1T, ← Matrix.mul_assoc]
    simpa [Matrix.transpose_apply] using (congrFun (congrFun hsymm β.2) β'.2).symm
  · rw [if_neg h, if_neg (Ne.symm h)]

include h₀ h₁ in
theorem rotA_push (θ : ℝ) (α α' : Fin L × Fin k) :
    ∑ β, ∑ β', blk (fun l => root (rotQ Q₀ Q₁ θ l)) β α * rotA Q₀ Q₁ θ β β' *
      blk (fun l => root (rotQ Q₀ Q₁ θ l)) β' α' =
    if α.1 = α'.1 then (Q₁ α.1 - Q₀ α.1) α.2 α'.2 else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single α.1]
  · have hinner : ∀ j : Fin k,
        ∑ β' : Fin L × Fin k,
          blk (fun l => root (rotQ Q₀ Q₁ θ l)) (α.1, j) α *
            rotA Q₀ Q₁ θ (α.1, j) β' *
            blk (fun l => root (rotQ Q₀ Q₁ θ l)) β' α' =
        ∑ j' : Fin k,
          blk (fun l => root (rotQ Q₀ Q₁ θ l)) (α.1, j) α *
            rotA Q₀ Q₁ θ (α.1, j) (α'.1, j') *
            blk (fun l => root (rotQ Q₀ Q₁ θ l)) (α'.1, j') α' := by
      intro j
      rw [Fintype.sum_prod_type, Finset.sum_eq_single α'.1]
      · exact fun l' _ hl' => Finset.sum_eq_zero fun j' _ => by simp [blk, hl']
      · simp
    simp_rw [hinner]
    by_cases h : α.1 = α'.1
    · rw [if_pos h]
      set B := root (rotQ Q₀ Q₁ θ α'.1)
      set D := Q₁ α'.1 - Q₀ α'.1
      have hterm : ∀ j j' : Fin k,
          blk (fun l => root (rotQ Q₀ Q₁ θ l)) (α.1, j) α *
            rotA Q₀ Q₁ θ (α.1, j) (α'.1, j') *
            blk (fun l => root (rotQ Q₀ Q₁ θ l)) (α'.1, j') α' =
          B α.2 j * (B⁻¹ * D * (B⁻¹).transpose) j j' * B.transpose j' α'.2 := by
        intro j j'
        simp [blk, rotA, h, B, D]
      simp_rw [hterm]
      have hmat : ∑ j : Fin k, ∑ j' : Fin k,
          B α.2 j * (B⁻¹ * D * (B⁻¹).transpose) j j' * B.transpose j' α'.2 =
          (B * (B⁻¹ * D * (B⁻¹).transpose) * B.transpose) α.2 α'.2 := by
        set M : Mat k := B⁻¹ * D * (B⁻¹).transpose
        calc ∑ j : Fin k, ∑ j' : Fin k, B α.2 j * M j j' * B.transpose j' α'.2
            = ∑ j' : Fin k, ∑ j : Fin k, B α.2 j * M j j' * B.transpose j' α'.2 := by
              rw [Finset.sum_comm]
          _ = ∑ j' : Fin k, (∑ j : Fin k, B α.2 j * M j j') * B.transpose j' α'.2 := by
              simp only [Finset.sum_mul]
          _ = (B * M * B.transpose) α.2 α'.2 := by
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun j' _ => ?_
              rw [Matrix.mul_apply]
      have hdet : IsUnit B.det := by
        rw [← Matrix.isUnit_iff_isUnit_det]
        exact root_isUnit (rotQ_posDef h₀ h₁ θ α'.1)
      have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdet
      have hBT : (B⁻¹).transpose * B.transpose = 1 := by
        rw [← Matrix.transpose_mul, hBB, Matrix.transpose_one]
      have hprod : B * (B⁻¹ * D * (B⁻¹).transpose) * B.transpose = D := by
        calc B * (B⁻¹ * D * (B⁻¹).transpose) * B.transpose
            = (B * B⁻¹) * D * ((B⁻¹).transpose * B.transpose) := by
              simp only [Matrix.mul_assoc]
          _ = 1 * D * 1 := by rw [hBB, hBT]
          _ = D := by simp
      rw [hmat, hprod, h]
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => by simp [rotA, h]
  · exact fun l _ hl => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun β' _ => by
      simp [blk, hl]
  · simp

/-- The family of tilted laws of the recursions along a segment. -/
def siteFlow : Flow (Fin L × Fin k) ν.supp where
  C₀ := blk fun l => root (Q₀ l)
  C₁ := blk fun l => root (Q₁ l)
  M := fun θ => blk fun l => root (rotQ Q₀ Q₁ θ l)
  cov := by
    intro θ α α'
    rw [blk_gram, blk_gram, blk_gram, root_mul_transpose (rotQ_posDef h₀ h₁ θ _).posSemidef,
      root_mul_transpose (h₀ _).posSemidef, root_mul_transpose (h₁ _).posSemidef]
    split_ifs
    · simp [rotQ]
    · simp
  X := fun θ => (rotTower ν ha h₀ h₁ h η θ).chain
  L := L
  a := a
  lev := fun α => α.1
  L_eq := fun _ => rfl
  a_eq := fun _ => rfl
  lev_eq := fun _ => rfl
  N := fun θ => blk fun l => (root (rotQ Q₀ Q₁ θ l))⁻¹
  inv := fun θ γ β => blk_inv (fun l => root_isUnit (rotQ_posDef h₀ h₁ θ l)) γ β
  M_block := fun θ α β hab => if_neg fun e => hab (congrArg Fin.val e)
  N_block := fun θ α β hab => if_neg fun e => hab (congrArg Fin.val e)
  G := rotG ν L a Q₀ Q₁ h η
  G_mild := fun _ hi => rotG_mild ν ha h₀ h₁ h η hi
  φ := fun θ => rotF ν L a Q₀ Q₁ h η 0 (pt θ 0)
  φ_mild := rot_value_mild ν ha h₀ h₁ h η
  h := fun s => h s
  η := fun s => η s
  slope := fun s α => (s : Vec k) α.2
  g_eq := fun θ i _ y => rot_g_eq ν ha h₀ h₁ h η θ i y
  base_eq := fun _ _ => rfl
  slope_eq := by
    intro θ s β
    change ∑ i, (s : Vec k) i * root (rotQ Q₀ Q₁ θ β.1) i β.2 = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single β.1]
    · exact Finset.sum_congr rfl fun i _ => by simp [blk, mul_comm]
    · exact fun l _ hl => Finset.sum_eq_zero fun i _ => by simp [blk, Ne.symm hl]
    · simp
  dir := fun θ =>
    { A := rotA Q₀ Q₁ θ
      symm := rotA_symm h₀ h₁ θ
      block := fun α β hab => if_neg fun e => hab (congrArg Fin.val e) }
  dir_eq := by
    intro θ α α'
    rw [rotA_push h₀ h₁, blk_gram, blk_gram, root_mul_transpose (h₀ _).posSemidef,
      root_mul_transpose (h₁ _).posSemidef]
    split_ifs
    · simp
    · simp

theorem siteFlow_value (θ : ℝ) : (siteFlow ν ha h₀ h₁ h η).φ θ =
    climb a (rotQ Q₀ Q₁ θ) (ν.terminal (rotH h η θ)) L 0 0 := rfl

end
end SpinGlass
