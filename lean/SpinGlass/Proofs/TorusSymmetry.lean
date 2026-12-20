-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Network
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace SpinGlass

namespace Torus
variable {d L : ℕ} [NeZero L]

private abbrev Point (d L : ℕ) := Fin d → Fin L

private def axis (L : ℕ) [NeZero L] (i : Fin d) : Point d L :=
  fun j => if j = i then 1 else 0

/-- Signed coordinate unit steps, without choosing an order on sites. -/
private def UnitStep (v : Point d L) : Prop :=
  ∃ i : Fin d, v = axis L i ∨ v = -axis L i

private theorem forward_iff (x y : Fin L) :
    (x.val + 1) % L = y.val ↔ y = x + 1 := by
  rw [Fin.ext_iff, Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, eq_comm]

private theorem step_pos (x y : Point d L) (i : Fin d) :
    y - x = axis L i ↔ (∀ j, j ≠ i → x j = y j) ∧ y i = x i + 1 := by
  rw [sub_eq_iff_eq_add, add_comm]
  constructor
  · rintro rfl
    exact ⟨fun j hj => by simp [axis,hj], by simp [axis]⟩
  · rintro ⟨hh,hi⟩
    funext j
    by_cases hj : j = i
    · subst j
      simpa [axis] using hi
    · simp [axis, hj, hh j hj]

private theorem step_iff (x y : Point d L) :
    (∃ i, (∀ j, j ≠ i → x j = y j) ∧
      (((x i).val + 1) % L = (y i).val ∨ ((y i).val + 1) % L = (x i).val)) ↔
      UnitStep (y-x) := by
  constructor
  · rintro ⟨i,hh,hi|hi⟩
    · exact ⟨i,Or.inl ((step_pos x y i).mpr ⟨hh,(forward_iff _ _).mp hi⟩)⟩
    · have hr := (step_pos y x i).mpr
        ⟨fun j hj => (hh j hj).symm, (forward_iff _ _).mp hi⟩
      exact ⟨i,Or.inr (by rw [← hr, neg_sub])⟩
  · rintro ⟨i,hi|hi⟩
    · obtain ⟨hh,h1⟩ := (step_pos x y i).mp hi
      exact ⟨i,hh,Or.inl ((forward_iff _ _).mpr h1)⟩
    · have hr : x - y = axis L i := by rw [← neg_sub y x, hi, neg_neg]
      obtain ⟨hh,h1⟩ := (step_pos y x i).mp hr
      exact ⟨i,fun j hj => (hh j hj).symm,Or.inr ((forward_iff _ _).mpr h1)⟩

private theorem reverse_iff (u : Point d L) : UnitStep (-u) ↔ UnitStep u := by
  constructor
  · rintro ⟨i,hi|hi⟩
    · exact ⟨i,Or.inr (by rw [← hi, neg_neg])⟩
    · exact ⟨i,Or.inl (neg_injective hi)⟩
  · rintro ⟨i,rfl|rfl⟩
    · exact ⟨i,Or.inr rfl⟩
    · exact ⟨i,Or.inl (neg_neg _)⟩

private def rotate (p : Equiv.Perm (Fin d)) : Equiv.Perm (Point d L) :=
  p.arrowCongr (Equiv.refl (Fin L))

private theorem rotate_axis (p : Equiv.Perm (Fin d)) (i : Fin d) :
    rotate p (axis L i) = axis L (p i) := by
  funext j
  simp [rotate, axis, Equiv.symm_apply_eq]

omit [NeZero L] in
private theorem rotate_neg (p : Equiv.Perm (Fin d)) (v : Point d L) :
    rotate p (-v) = -rotate p v := rfl

private theorem rotate_step (p : Equiv.Perm (Fin d)) (v : Point d L) :
    UnitStep (rotate p v) ↔ UnitStep v := by
  constructor
  · rintro ⟨i, hi|hi⟩
    · refine ⟨p.symm i,Or.inl ((rotate p).injective ?_)⟩
      rw [hi,rotate_axis,p.apply_symm_apply]
    · refine ⟨p.symm i,Or.inr ((rotate p).injective ?_)⟩
      rw [hi,rotate_neg,rotate_axis,p.apply_symm_apply]
  · rintro ⟨i,rfl|rfl⟩
    · exact ⟨p i,Or.inl (rotate_axis p i)⟩
    · exact ⟨p i,Or.inr (by rw [rotate_neg,rotate_axis])⟩

private def Preserves (f : Equiv.Perm (Point d L)) : Prop :=
  ∀ u v, UnitStep (f v - f u) ↔ UnitStep (v-u)

private theorem affine_move (p : Equiv.Perm (Fin d)) (x z : Point d L) :
    ∃ f : Equiv.Perm (Point d L), f x = z ∧
      (∀ y, f y = rotate p (y-x) + z) ∧ Preserves f := by
  let f := ((Equiv.subRight x).trans (rotate p)).trans (Equiv.addRight z)
  have hf (y) : f y = rotate p (y-x) + z := rfl
  refine ⟨f, ?_, hf, ?_⟩
  · rw [hf, sub_self]
    have h0 : rotate p (0 : Point d L) = 0 := rfl
    rw [h0,zero_add]
  · intro u v
    have hsub : f v - f u = rotate p (v-u) := by
      funext j
      change v (p.symm j) - x (p.symm j) + z j - (u (p.symm j) - x (p.symm j) + z j) =
        v (p.symm j) - u (p.symm j)
      abel
    rw [hsub, rotate_step]

private theorem reverse_at (z : Point d L) :
    ∃ f : Equiv.Perm (Point d L), f z = z ∧
      (∀ y, f y = -(y-z) + z) ∧ Preserves f := by
  let f := ((Equiv.subRight z).trans (Equiv.neg (Point d L))).trans (Equiv.addRight z)
  have hf (y) : f y = -(y-z) + z := rfl
  refine ⟨f,by simp [hf],hf,?_⟩
  intro u v
  rw [show f v - f u = -(v-u) by rw [hf,hf]; abel, reverse_iff]

private theorem move_edge {x y z w : Point d L} (h1 : UnitStep (y-x)) (h2 : UnitStep (w-z)) :
    ∃ f : Equiv.Perm (Point d L), f x = z ∧ f y = w ∧ Preserves f := by
  obtain ⟨i,hi⟩ := h1
  obtain ⟨j,hj⟩ := h2
  let p := Equiv.swap i j
  obtain ⟨f,hx,hf,hpf⟩ := affine_move p x z
  have ha : rotate p (axis L i) = axis L j := by rw [rotate_axis,Equiv.swap_apply_left]
  have hd : f y - z = w-z ∨ f y - z = -(w-z) := by
    rw [hf, add_sub_cancel_right]
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> simp only [hi,hj,rotate_neg,ha,neg_neg] <;> simp
  rcases hd with h|h
  · exact ⟨f,hx,by simpa using congrArg (fun v => v + z) h,hpf⟩
  · obtain ⟨r,hz,hr,hpr⟩ := reverse_at z
    refine ⟨f.trans r,by rw [Equiv.trans_apply,hx,hz],?_,?_⟩
    · rw [Equiv.trans_apply,hr,h,neg_neg,sub_add_cancel]
    · exact fun u v => (hpr (f u) (f v)).trans (hpf u v)

end Torus

open Torus in
/-- Translation of the cyclic coordinates sends any vertex to any
other, preserving every entry of the variance matrix. -/
theorem Torus.vertex_transitive {N : Network} {d L : ℕ} (h : Torus N d L) (x y : Site N) :
    ∃ e : Equiv.Perm (Site N), e x = y ∧ ∀ u v, N.S (e u) (e v) = N.S u v := by
  obtain ⟨_,hL,e,hS⟩ := h
  have : NeZero L := NeZero.of_pos (by omega)
  obtain ⟨f,hx,_,hp⟩ := affine_move (Equiv.refl _) (e x) (e y)
  refine ⟨(e.trans f).trans e.symm, by simp [hx], ?_⟩
  intro u v
  rw [hS,hS]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact if_congr ((step_iff _ _).trans ((hp _ _).trans (step_iff _ _).symm)) rfl rfl

open Torus in
/-- A coordinate swap and, if necessary, reflection after translation
transport one directed nearest-neighbor edge to any other. -/
theorem Torus.edge_transitive {N : Network} {d L : ℕ} (h : Torus N d L)
    {x y z w : Site N} (hxy : 0 < N.S x y) (hzw : 0 < N.S z w) :
    ∃ e : Equiv.Perm (Site N), e x = z ∧ e y = w ∧ ∀ u v, N.S (e u) (e v) = N.S u v := by
  obtain ⟨_,hL,e,hS⟩ := h
  have : NeZero L := NeZero.of_pos (by omega)
  have step_of_pos : ∀ a b, 0 < N.S a b → UnitStep (e b - e a) := by
    intro a b hab
    rw [hS] at hab
    apply (step_iff _ _).mp
    split at hab
    · assumption
    · exact (lt_irrefl _ hab).elim
  obtain ⟨f,hx,hy,hp⟩ := move_edge (step_of_pos x y hxy) (step_of_pos z w hzw)
  refine ⟨(e.trans f).trans e.symm, by simp [hx], by simp [hy], ?_⟩
  intro u v
  rw [hS,hS]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact if_congr ((step_iff _ _).trans ((hp _ _).trans (step_iff _ _).symm)) rfl rfl

end SpinGlass
