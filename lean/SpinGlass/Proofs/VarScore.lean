-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.VarChart
public import SpinGlass.Proofs.ChainTower

/-! The rate of the whole law is centered, and its conditional means are the rates of
the prefix laws. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Flow
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (Y : Flow ι σ)

private lemma pd_const {κ : Type} [Fintype κ] [DecidableEq κ] (c : ℝ) (α : κ) (x : κ → ℝ) :
    pd α (fun _ : κ → ℝ => c) x = 0 := by
  simp [pd, (hasFDerivAt_const c x).fderiv]

private lemma pd_const_mul {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (c : ℝ) (α : κ) (x : κ → ℝ) :
    pd α (fun y => c * f y) x = c * pd α f x := by
  rw [pd_mul contDiff_const hf, pd_const, zero_mul, zero_add]

private lemma pd_finset_sum {κ τ : Type} [Fintype κ] [DecidableEq κ] (s : Finset τ)
    {F : τ → (κ → ℝ) → ℝ} (hF : ∀ k ∈ s, ContDiff ℝ 1 (F k)) (α : κ) (x : κ → ℝ) :
    ContDiff ℝ 1 (fun y => ∑ k ∈ s, F k y) ∧
    pd α (fun y => ∑ k ∈ s, F k y) x = ∑ k ∈ s, pd α (F k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : κ → ℝ => (0 : ℝ))), ?_⟩
    simpa using pd_const (0 : ℝ) α x
  | @insert a s ha ih =>
    have hFa : ContDiff ℝ 1 (F a) := hF a (Finset.mem_insert_self a s)
    have ⟨hFs, hpd⟩ := ih fun k hk => hF k (Finset.mem_insert_of_mem hk)
    refine ⟨?_, ?_⟩
    · simpa [Finset.sum_insert ha] using hFa.add hFs
    · simp_rw [Finset.sum_insert ha]
      rw [pd_add hFa hFs, hpd]

private lemma hasDerivAt_finset_sum {τ : Type*} (s : Finset τ)
    {f : τ → ℝ → ℝ} {f' : τ → ℝ} {x : ℝ}
    (h : ∀ k ∈ s, HasDerivAt (f k) (f' k) x) :
    HasDerivAt (fun t => ∑ k ∈ s, f k t) (∑ k ∈ s, f' k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma pd_eq_pd_unit {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (α : κ) (x : κ → ℝ) :
    pd α f x =
      pd () (fun t : Unit → ℝ => f (affine (fun _ γ => if γ = α then 1 else 0) x t)) 0 := by
  have h0 : affine (fun (_ : Unit) γ => if γ = α then (1 : ℝ) else 0) x 0 = x := by
    ext γ; simp [affine]
  rw [pd_comp_affine hf]
  simp [h0, ite_mul, Finset.sum_ite_eq']

private lemma pd_eq_of_line_eq {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) {α : κ} {x x' : κ → ℝ}
    (h : ∀ t : ℝ, f (fun γ => x γ + if γ = α then t else 0) =
      f (fun γ => x' γ + if γ = α then t else 0)) :
    pd α f x = pd α f x' := by
  rw [pd_eq_pd_unit hf α x, pd_eq_pd_unit hf α x']
  have hfun : (fun t : Unit → ℝ => f (affine (fun _ γ => if γ = α then 1 else 0) x t)) =
      (fun t : Unit → ℝ => f (affine (fun _ γ => if γ = α then 1 else 0) x' t)) := by
    ext t
    convert h (t ()) using 2 <;>
      · ext γ; by_cases hγ : γ = α <;> simp [affine, hγ]
  rw [hfun]

private lemma pd_eq_zero_of_line_const {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) {α : κ} {x : κ → ℝ}
    (h : ∀ t : ℝ, f (fun γ => x γ + if γ = α then t else 0) = f x) :
    pd α f x = 0 := by
  rw [pd_eq_pd_unit hf α x]
  have hfun : (fun t : Unit → ℝ => f (affine (fun _ γ => if γ = α then 1 else 0) x t)) =
      fun _ => f x := by
    ext t
    convert h (t ()) using 2
    ext γ; by_cases hγ : γ = α <;> simp [affine, hγ]
  rw [hfun, pd_const]

private lemma pd_prefix {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (lev : ι → ℕ) (i : ℕ)
    (hpre : ∀ u v, (∀ α, lev α ≤ i → u α = v α) → f u = f v)
    (β : ι) {y y' : ι → ℝ} (hy : ∀ α, lev α ≤ i → y α = y' α) :
    pd β f y = pd β f y' := by
  refine pd_eq_of_line_eq hf fun t => hpre _ _ fun γ hγ => ?_
  rw [hy γ hγ]

private lemma pd_prefix_later {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (lev : ι → ℕ) (i : ℕ)
    (hpre : ∀ u v, (∀ α, lev α ≤ i → u α = v α) → f u = f v)
    {β : ι} (hβ : ¬ lev β ≤ i) (y : ι → ℝ) :
    pd β f y = 0 := by
  refine pd_eq_zero_of_line_const hf fun t => hpre _ _ fun γ hγ => ?_
  have hne : γ ≠ β := fun h => hβ (h ▸ hγ)
  simp [hne]

private lemma inv_comm (θ : ℝ) (α γ : ι) :
    ∑ β, Y.N θ α β * Y.M θ β γ = if α = γ then 1 else 0 := by
  let f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v a => ∑ b, Y.M θ a b * v b
      map_add' := fun u v => by
        ext a
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext a
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring }
  let g : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v a => ∑ b, Y.N θ a b * v b
      map_add' := fun u v => by
        ext a
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext a
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring }
  have hfg : ∀ v, f (g v) = v := fun v => by
    ext a
    change ∑ b, Y.M θ a b * ∑ c, Y.N θ b c * v c = v a
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ c, ∑ b, Y.M θ a b * (Y.N θ b c * v c)
        = ∑ c, (∑ b, Y.M θ a b * Y.N θ b c) * v c := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ c, (if a = c then (1 : ℝ) else 0) * v c := by
            refine Finset.sum_congr rfl fun c _ => by rw [Y.inv θ a c]
      _ = v a := by simp
  have hsurj : Function.Surjective f := fun v => ⟨g v, hfg v⟩
  have hinj : Function.Injective f := by rwa [LinearMap.injective_iff_surjective]
  have hgf : ∀ v, g (f v) = v := fun v => hinj (by rw [hfg])
  let eγ : ι → ℝ := Pi.single γ (1 : ℝ)
  have h1 := congr_fun (hgf eγ) α
  have hf_single : ∀ b, f eγ b = Y.M θ b γ := fun b => by
    change ∑ c, Y.M θ b c * eγ c = Y.M θ b γ
    rw [Finset.sum_eq_single γ]
    · simp [eγ]
    · intro c _ hc
      simp [eγ, Pi.single_apply, hc]
    · simp
  have h2 : ∑ β, Y.N θ α β * Y.M θ β γ = g (f eγ) α := by
    change ∑ β, Y.N θ α β * Y.M θ β γ = ∑ β, Y.N θ α β * f eγ β
    refine Finset.sum_congr rfl fun β _ => by rw [hf_single]
  rw [h2, h1]
  simp only [eγ, Pi.single_apply]

private lemma affine_N_M (θ : ℝ) (y : ι → ℝ) :
    affine (Y.N θ) 0 (affine (Y.M θ) 0 y) = y := by
  ext β
  simp only [affine, Pi.zero_apply, zero_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ γ, ∑ α, Y.N θ α β * (Y.M θ γ α * y γ)
      = ∑ γ, (∑ α, Y.M θ γ α * Y.N θ α β) * y γ := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by ring
    _ = ∑ γ, (if γ = β then (1 : ℝ) else 0) * y γ := by
          refine Finset.sum_congr rfl fun γ _ => by rw [Y.inv θ γ β]
    _ = y β := by simp

private lemma affine_M_N (θ : ℝ) (z : ι → ℝ) :
    affine (Y.M θ) 0 (affine (Y.N θ) 0 z) = z := by
  ext γ
  simp only [affine, Pi.zero_apply, zero_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ α, ∑ β, Y.M θ β γ * (Y.N θ α β * z α)
      = ∑ α, (∑ β, Y.N θ α β * Y.M θ β γ) * z α := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ => by ring
    _ = ∑ α, (if α = γ then (1 : ℝ) else 0) * z α := by
          refine Finset.sum_congr rfl fun α _ => by rw [Y.inv_comm θ α γ]
    _ = z γ := by simp

private lemma affine_M_prefix (θ : ℝ) (i : ℕ) {y y' : ι → ℝ}
    (hy : ∀ α, Y.lev α ≤ i → y α = y' α) :
    ∀ β, Y.lev β ≤ i → affine (Y.M θ) 0 y β = affine (Y.M θ) 0 y' β := by
  intro β hβ
  simp only [affine, Pi.zero_apply, zero_add]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases hlev : Y.lev α = Y.lev β
  · rw [hy α (hlev ▸ hβ)]
  · rw [Y.M_block θ α β hlev, zero_mul, zero_mul]

private lemma affine_N_prefix (θ : ℝ) (i : ℕ) {z z' : ι → ℝ}
    (hz : ∀ α, Y.lev α ≤ i → z α = z' α) :
    ∀ β, Y.lev β ≤ i → affine (Y.N θ) 0 z β = affine (Y.N θ) 0 z' β := by
  intro β hβ
  simp only [affine, Pi.zero_apply, zero_add]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases hlev : Y.lev α = Y.lev β
  · rw [hz α (hlev ▸ hβ)]
  · rw [Y.N_block θ α β hlev, zero_mul, zero_mul]

private lemma G_prefix {i : ℕ} (hi : i < Y.L) (θ : ℝ) {z z' : ι → ℝ}
    (hz : ∀ α, Y.lev α ≤ i → z α = z' α) :
    Y.G i (pt θ z) = Y.G i (pt θ z') := by
  have hiX : i < (Y.X θ).L := by rw [Y.L_eq]; exact hi
  rw [← Y.affine_M_N θ z, ← Y.affine_M_N θ z', ← Y.g_eq θ i hi, ← Y.g_eq θ i hi]
  refine (Y.X θ).prefix_only i hiX _ _ fun β hβ => ?_
  rw [Y.lev_eq θ] at hβ
  exact Y.affine_N_prefix θ i hz β hβ

private lemma pd_none_G_prefix {i : ℕ} (hi : i < Y.L) (θ : ℝ) {z z' : ι → ℝ}
    (hz : ∀ α, Y.lev α ≤ i → z α = z' α) :
    pd none (Y.G i) (pt θ z) = pd none (Y.G i) (pt θ z') := by
  refine pd_eq_of_line_eq (Y.G_mild i hi).1 fun t => ?_
  have h1 : (fun o => pt θ z o + if o = none then t else 0) = pt (θ + t) z := by
    ext o; cases o <;> simp [pt]
  have h2 : (fun o => pt θ z' o + if o = none then t else 0) = pt (θ + t) z' := by
    ext o; cases o <;> simp [pt]
  rw [h1, h2]
  exact Y.G_prefix hi (θ + t) hz

private def atMat (θ : ℝ) : ι → Option ι → ℝ := fun β o => o.elim 0 (fun α => Y.M θ β α)

private lemma affine_atMat (θ : ℝ) (y : ι → ℝ) :
    affine (Y.atMat θ) (pt θ 0) y = Y.at' θ y := by
  ext o
  cases o with
  | none => simp [affine, atMat, Rot.at', pt]
  | some α => simp [affine, atMat, Rot.at', pt]

private def projN (θ : ℝ) : Option ι → ι → ℝ := fun o β => o.elim 0 (fun α => Y.N θ α β)

private lemma affine_projN_at' (θ t : ℝ) (y : ι → ℝ) :
    affine (Y.projN θ) 0 (Y.at' t y) = affine (Y.N θ) 0 (affine (Y.M t) 0 y) := by
  ext β
  simp [affine, projN, Rot.at', pt, Fintype.sum_option]

private lemma tame_at {f : (Option ι → ℝ) → ℝ} (hf : Tame f) (θ : ℝ) :
    Tame (fun y => f (Y.at' θ y)) := by
  simpa only [Y.affine_atMat] using hf.comp_affine (Y.atMat θ) (pt θ 0)

private lemma pd_at {u : (Option ι → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (θ : ℝ) (β : ι) (y : ι → ℝ) :
    pd β (fun y => u (Y.at' θ y)) y = ∑ α, Y.M θ β α * pd (some α) u (Y.at' θ y) := by
  have hfun : (fun y => u (Y.at' θ y)) = fun y => u (affine (Y.atMat θ) (pt θ 0) y) := by
    ext z; rw [Y.affine_atMat]
  rw [hfun, pd_comp_affine hu, Fintype.sum_option]
  simp [atMat, Y.affine_atMat]

private lemma pd_pd_at {u : (Option ι → ℝ) → ℝ} (hu : Tame u) (θ : ℝ) (β β' : ι) (y : ι → ℝ) :
    pd β (pd β' (fun y => u (Y.at' θ y))) y =
      ∑ α', ∑ α, Y.M θ β' α' * Y.M θ β α * pd (some α) (pd (some α') u) (Y.at' θ y) := by
  have h1 : pd β' (fun y => u (Y.at' θ y)) =
      fun y => ∑ α', Y.M θ β' α' * pd (some α') u (Y.at' θ y) :=
    funext (Y.pd_at (hu.contDiff 1) θ β')
  have hcomp : ∀ α', ContDiff ℝ 1 (fun y => pd (some α') u (Y.at' θ y)) := fun α' =>
    (Y.tame_at (hu.pd (some α')) θ).contDiff 1
  have hcd : ∀ α' ∈ (Finset.univ : Finset ι),
      ContDiff ℝ 1 (fun y => Y.M θ β' α' * pd (some α') u (Y.at' θ y)) := fun α' _ =>
    contDiff_const.mul (hcomp α')
  rw [h1, (pd_finset_sum Finset.univ hcd β y).2]
  refine Finset.sum_congr rfl fun α' _ => ?_
  rw [pd_const_mul (hcomp α'), Y.pd_at ((hu.pd (some α')).contDiff 1) θ β y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

private lemma lap_at {u : (Option ι → ℝ) → ℝ} (hu : Tame u) (θ : ℝ) (y : ι → ℝ) :
    Y.lap u (Y.at' θ y) =
      ∑ β, ∑ β', (Y.dir θ).A β β' * pd β (pd β' (fun y => u (Y.at' θ y))) y := by
  simp_rw [Y.pd_pd_at hu θ _ _ y, Finset.mul_sum]
  rw [Rot.lap]
  calc
    ∑ α, ∑ α', Y.D α α' * pd (some α) (pd (some α') u) (Y.at' θ y)
      = ∑ α, ∑ α', (∑ β, ∑ β', Y.M θ β α * (Y.dir θ).A β β' * Y.M θ β' α') *
          pd (some α) (pd (some α') u) (Y.at' θ y) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
          rw [Y.dir_eq θ α α', Rot.D]
    _ = ∑ α, ∑ α', ∑ β, ∑ β',
          (Y.dir θ).A β β' * (Y.M θ β' α' * Y.M θ β α *
            pd (some α) (pd (some α') u) (Y.at' θ y)) := by
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ =>
            Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => by ring
    _ = ∑ α, ∑ β, ∑ α', ∑ β',
          (Y.dir θ).A β β' * (Y.M θ β' α' * Y.M θ β α *
            pd (some α) (pd (some α') u) (Y.at' θ y)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ β, ∑ α, ∑ α', ∑ β',
          (Y.dir θ).A β β' * (Y.M θ β' α' * Y.M θ β α *
            pd (some α) (pd (some α') u) (Y.at' θ y)) := Finset.sum_comm
    _ = ∑ β, ∑ α, ∑ β', ∑ α',
          (Y.dir θ).A β β' * (Y.M θ β' α' * Y.M θ β α *
            pd (some α) (pd (some α') u) (Y.at' θ y)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ β, ∑ β', ∑ α, ∑ α',
          (Y.dir θ).A β β' * (Y.M θ β' α' * Y.M θ β α *
            pd (some α) (pd (some α') u) (Y.at' θ y)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ β, ∑ β', ∑ α', ∑ α,
          (Y.dir θ).A β β' * (Y.M θ β' α' * Y.M θ β α *
            pd (some α) (pd (some α') u) (Y.at' θ y)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma rate_G_prefix {i : ℕ} (hi : i < Y.L) (θ : ℝ) {y y' : ι → ℝ}
    (hy : ∀ α, Y.lev α ≤ i → y α = y' α) :
    Y.rate (Y.G i) (Y.at' θ y) = Y.rate (Y.G i) (Y.at' θ y') := by
  have hiX : i < (Y.X θ).L := by rw [Y.L_eq]; exact hi
  have hG_tame : Tame (Y.G i) := (Y.G_mild i hi).tame
  have hG_cd : ContDiff ℝ 1 (Y.G i) := (Y.G_mild i hi).1
  have hg_eq : (fun u => Y.G i (Y.at' θ u)) = (Y.X θ).g i :=
    funext fun u => (Y.g_eq θ i hi u).symm
  have hg_pre : ∀ u v, (∀ α, Y.lev α ≤ i → u α = v α) → (Y.X θ).g i u = (Y.X θ).g i v := by
    intro u v huv
    exact (Y.X θ).prefix_only i hiX u v fun α hα => by rw [Y.lev_eq θ] at hα; exact huv α hα
  have hg_cd : ContDiff ℝ 1 ((Y.X θ).g i) := ((Y.X θ).mild i hiX).1
  have hpd_g_cd : ∀ β', ContDiff ℝ 1 (pd β' ((Y.X θ).g i)) := fun β' =>
    (((Y.X θ).mild i hiX).2 β').contDiff 1
  have hpd_none : pd none (Y.G i) (Y.at' θ y) = pd none (Y.G i) (Y.at' θ y') :=
    Y.pd_none_G_prefix hi θ (Y.affine_M_prefix θ i hy)
  have hlap : Y.lap (Y.G i) (Y.at' θ y) = Y.lap (Y.G i) (Y.at' θ y') := by
    rw [Y.lap_at hG_tame θ y, Y.lap_at hG_tame θ y', hg_eq]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
    congr 1
    exact pd_prefix (hpd_g_cd β') Y.lev i
      (fun u v huv => pd_prefix hg_cd Y.lev i hg_pre β' huv) β hy
  have hdot : Y.dot (Y.G i) (Y.G i) (Y.at' θ y) = Y.dot (Y.G i) (Y.G i) (Y.at' θ y') := by
    rw [Y.dot_at hG_cd hG_cd θ y, Y.dot_at hG_cd hG_cd θ y', hg_eq]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
    rw [pd_prefix hg_cd Y.lev i hg_pre β hy, pd_prefix hg_cd Y.lev i hg_pre β' hy]
  have hom : Rot.om (Y.at' θ y) = Rot.om (Y.at' θ y') := by simp [Rot.om, Rot.at', pt]
  simp only [Rot.rate, Rot.heatOp, hpd_none, hlap, hdot, hom]

private lemma E_add (X : Chain ι σ) {b₁ b₂ : Chain.Fn ι σ}
    (h₁ : Chain.TameS b₁) (h₂ : Chain.TameS b₂) :
    X.E (fun s y => b₁ s y + b₂ s y) = X.E b₁ + X.E b₂ := by
  simp only [Chain.E, mul_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact integral_add (X.integrable_E h₁ s) (X.integrable_E h₂ s)

private lemma E_sub (X : Chain ι σ) {b₁ b₂ : Chain.Fn ι σ}
    (h₁ : Chain.TameS b₁) (h₂ : Chain.TameS b₂) :
    X.E (fun s y => b₁ s y - b₂ s y) = X.E b₁ - X.E b₂ := by
  simp only [Chain.E, mul_sub]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact integral_sub (X.integrable_E h₁ s) (X.integrable_E h₂ s)

private lemma E_const_mul (X : Chain ι σ) (c : ℝ) (b : Chain.Fn ι σ) :
    X.E (fun s y => c * b s y) = c * X.E b := by
  simp only [Chain.E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_const_mul]
  congr 1; ext y; ring

private lemma E_finset_sum (X : Chain ι σ) {τ : Type} (u : Finset τ)
    {F : τ → Chain.Fn ι σ} (hF : ∀ k ∈ u, Chain.TameS (F k)) :
    X.E (fun s y => ∑ k ∈ u, F k s y) = ∑ k ∈ u, X.E (F k) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [Chain.E]
  | @insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hFa : Chain.TameS (F a) := hF a (Finset.mem_insert_self a u)
    have hFu : Chain.TameS (fun s y => ∑ k ∈ u, F k s y) := fun s =>
      Reg.sum u fun k hk => hF k (Finset.mem_insert_of_mem hk) s
    rw [E_add X hFa hFu, ih fun k hk => hF k (Finset.mem_insert_of_mem hk)]

private lemma measurePreserving_sumPiEquivProdPi_symm (κ : Type) [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ κ => ℝ)).symm
      ((stdG κ).prod (stdG κ)) (stdG (κ ⊕ κ)) := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ κ => ℝ)
  refine ⟨e.symm.measurable, ?_⟩
  change Measure.map e.symm ((stdG κ).prod (stdG κ)) =
    Measure.pi (fun _ : κ ⊕ κ => gaussianReal 0 1)
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : e.symm ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun α => s (Sum.inl α)) ×ˢ (Set.univ.pi fun β => s (Sum.inr β)) := by
    ext ⟨y, z⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun α => h (Sum.inl α), fun β => h (Sum.inr β)⟩
    · rintro ⟨hy, hz⟩ (α | β)
      · exact hy α
      · exact hz β
  rw [hpre, Measure.prod_prod]
  simp only [stdG, Measure.pi_pi]
  exact (Fintype.prod_sum_type fun x => gaussianReal 0 1 (s x)).symm

private lemma integral_stdG_sum {H : (ι ⊕ ι → ℝ) → ℝ} (hH : Tame H) :
    (∫ y, ∫ z, H (Sum.elim y z) ∂stdG ι ∂stdG ι) = ∫ p, H p ∂stdG (ι ⊕ ι) := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)
  have hmp := measurePreserving_sumPiEquivProdPi_symm ι
  have hprod_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => H (e.symm p))
      ((stdG ι).prod (stdG ι)) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hH.integrable
  have hcomp : ∫ p, H (e.symm p) ∂((stdG ι).prod (stdG ι)) = ∫ x, H x ∂stdG (ι ⊕ ι) :=
    hmp.integral_comp e.symm.measurableEmbedding H
  have he : ∀ y z, e.symm (y, z) = Sum.elim y z := fun _ _ => by ext x; cases x <;> rfl
  rw [← hcomp, MeasureTheory.integral_prod _ hprod_int]
  simp_rw [he]

private def spliceMat (X : Chain ι σ) (i : ℕ) : (ι ⊕ ι) → ι → ℝ
  | Sum.inl β, α => if β = α ∧ X.lev α ≤ i then 1 else 0
  | Sum.inr β, α => if β = α ∧ ¬ X.lev α ≤ i then 1 else 0

private lemma affine_spliceMat (X : Chain ι σ) (i : ℕ) (y z : ι → ℝ) :
    affine (spliceMat X i) 0 (Sum.elim y z) = X.splice i y z := by
  ext α
  simp only [affine, Pi.zero_apply, zero_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Chain.splice]
  by_cases hα : X.lev α ≤ i <;> simp [spliceMat, hα]

private lemma E_prefix (X : Chain ι σ) {i : ℕ} (hi : i < X.L) {f : (ι → ℝ) → ℝ}
    (hf : Tame f) (hpre : ∀ y z, (∀ α, X.lev α ≤ i → y α = z α) → f y = f z) :
    X.E (fun _ => f) = ∫ y, Real.exp (X.g i y) * f y ∂stdG ι := by
  have hcov : ∀ α α', ∑ β : ι ⊕ ι, spliceMat X i β α * spliceMat X i β α' =
      ∑ β : ι, (if β = α then (1 : ℝ) else 0) * (if β = α' then 1 else 0) := by
    intro α α'
    rw [Fintype.sum_sum_type]
    have hL : ∑ β : ι, spliceMat X i (Sum.inl β) α * spliceMat X i (Sum.inl β) α' =
        spliceMat X i (Sum.inl α) α * spliceMat X i (Sum.inl α) α' :=
      Finset.sum_eq_single α (fun β _ hne => by simp [spliceMat, hne]) (by simp)
    have hR : ∑ β : ι, spliceMat X i (Sum.inr β) α * spliceMat X i (Sum.inr β) α' =
        spliceMat X i (Sum.inr α) α * spliceMat X i (Sum.inr α) α' :=
      Finset.sum_eq_single α (fun β _ hne => by simp [spliceMat, hne]) (by simp)
    have hI : ∑ β : ι, (if β = α then (1 : ℝ) else 0) * (if β = α' then 1 else 0) =
        (if α = α then (1 : ℝ) else 0) * (if α = α' then 1 else 0) :=
      Finset.sum_eq_single α (fun β _ hne => by simp [hne]) (by simp)
    rw [hL, hR, hI]
    by_cases h : α = α'
    · subst h
      by_cases hl : X.lev α ≤ i <;> simp [spliceMat, hl]
    · simp [spliceMat, h]
  have hid : ∀ y : ι → ℝ, affine (fun β α => if β = α then (1 : ℝ) else 0) 0 y = y := fun y => by
    ext α; simp [affine]
  have hsub : (Finset.univ : Finset (ι ⊕ ι)) ⊆ (Finset.univ : Finset ι).disjSum Finset.univ := by
    intro x _; cases x <;> simp
  have h_each : ∀ s : σ,
      (∫ y, ∫ z, Real.exp (X.J s (X.splice i y z)) * f (X.splice i y z) ∂stdG ι ∂stdG ι) =
        ∫ y, Real.exp (X.J s y) * f y ∂stdG ι := fun s => by
    let h : (ι → ℝ) → ℝ := fun u => Real.exp (X.J s u) * f u
    have hh : Tame h := (X.mild_J s).exp_tame.mul hf
    have hH : Tame (fun p : ι ⊕ ι → ℝ => h (affine (spliceMat X i) 0 p)) :=
      hh.comp_affine (spliceMat X i) 0
    calc
      (∫ y, ∫ z, h (X.splice i y z) ∂stdG ι ∂stdG ι)
        = ∫ y, ∫ z, h (affine (spliceMat X i) 0 (Sum.elim y z)) ∂stdG ι ∂stdG ι := by
            simp_rw [affine_spliceMat]
      _ = ∫ p, h (affine (spliceMat X i) 0 p) ∂stdG (ι ⊕ ι) := integral_stdG_sum hH
      _ = ∫ y, h (affine (fun β α => if β = α then (1 : ℝ) else 0) 0 y) ∂stdG ι :=
            integral_affine_eq (spliceMat X i) (fun β α => if β = α then 1 else 0) hcov (hh 0).1
      _ = ∫ y, h y ∂stdG ι := by simp_rw [hid]
  have hsum_int : ∀ s ∈ (Finset.univ : Finset σ),
      Integrable (fun y => ∫ z, Real.exp (X.J s (X.splice i y z)) * f (X.splice i y z) ∂stdG ι)
        (stdG ι) := fun s _ => by
    let h : (ι → ℝ) → ℝ := fun u => Real.exp (X.J s u) * f u
    have hh : Tame h := (X.mild_J s).exp_tame.mul hf
    have hH : Tame (fun p : ι ⊕ ι → ℝ => h (affine (spliceMat X i) 0 p)) :=
      hh.comp_affine (spliceMat X i) 0
    have hint : Integrable (fun y => ∫ z, h (affine (spliceMat X i) 0 (Sum.elim y z)) ∂stdG ι)
        (stdG ι) := Tame.integrable (reg_integral (hH.mono hsub)).1
    simpa only [affine_spliceMat] using hint
  calc
    X.E (fun _ => f)
      = ∑ s, ∫ y, Real.exp (X.J s y) * f y ∂stdG ι := rfl
    _ = ∑ s, ∫ y, ∫ z, Real.exp (X.J s (X.splice i y z)) * f (X.splice i y z) ∂stdG ι ∂stdG ι :=
          Finset.sum_congr rfl fun s _ => (h_each s).symm
    _ = ∫ y, ∑ s, ∫ z, Real.exp (X.J s (X.splice i y z)) * f (X.splice i y z) ∂stdG ι ∂stdG ι :=
          (MeasureTheory.integral_finset_sum Finset.univ hsum_int).symm
    _ = ∫ y, Real.exp (X.g i y) * f y ∂stdG ι := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          rw [X.marginal i hi y, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← MeasureTheory.integral_mul_const]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          have hfy : f (X.splice i y z) = f y := hpre _ _ fun α hα => by simp [Chain.splice, hα]
          rw [hfy]
          rfl

private lemma gaussianReal_Ioo_pos (a : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < gaussianReal 0 1 (Set.Ioo (a - r) (a + r)) := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((|a| + r) ^ 2) / 2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hmeas : MeasurableSet (Set.Ioo (a - r) (a + r)) := measurableSet_Ioo
  have hvol : 0 < ENNReal.ofReal c * volume (Set.Ioo (a - r) (a + r)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  refine lt_of_lt_of_le hvol ?_
  have hgr : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) := by simp [gaussianReal]
  rw [hgr]
  simp only [MeasureTheory.withDensity_apply, hmeas]
  have hconst : ENNReal.ofReal c * volume (Set.Ioo (a - r) (a + r)) =
      ∫⁻ _ in Set.Ioo (a - r) (a + r), ENNReal.ofReal c ∂volume := by simp
  rw [hconst]
  refine MeasureTheory.lintegral_mono_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_mem hmeas] with t ht
  have htab : |t| ≤ |a| + r := by
    rw [abs_le]
    have h1 : -|a| ≤ a := (abs_le.mp (le_refl |a|)).1
    have h2 : a ≤ |a| := le_abs_self a
    constructor <;> linarith [ht.1, ht.2]
  have hsq : t ^ 2 ≤ (|a| + r) ^ 2 := by
    have hnonneg : 0 ≤ |a| + r := by positivity
    calc
      t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      _ ≤ (|a| + r) ^ 2 := by nlinarith [abs_nonneg t]
  have hpdf : c ≤ gaussianPDFReal 0 1 t := by
    have hpdf_eq : gaussianPDFReal 0 1 t =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, one_div, Real.sqrt_inv,
        neg_div]
    rw [hpdf_eq]
    dsimp only [c]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  simpa [gaussianPDF] using ENNReal.ofReal_le_ofReal hpdf

private lemma eq_zero_of_integral_eq_zero {F : (ι → ℝ) → ℝ} (hcont : Continuous F)
    (hnn : ∀ y, 0 ≤ F y) (hint : Integrable F (stdG ι))
    (hzero : ∫ y, F y ∂stdG ι = 0) (y₀ : ι → ℝ) : F y₀ = 0 := by
  by_contra hne
  have hpos : 0 < F y₀ := lt_of_le_of_ne (hnn y₀) (Ne.symm hne)
  set ε : ℝ := F y₀ / 2
  have hε : 0 < ε := half_pos hpos
  have hopen : IsOpen {y | ε < F y} := isOpen_lt continuous_const hcont
  have hmem : y₀ ∈ {y | ε < F y} := by change F y₀ / 2 < F y₀; linarith
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen y₀ hmem
  let B : Set (ι → ℝ) := Set.univ.pi fun α => Set.Ioo (y₀ α - r) (y₀ α + r)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hB_sub : B ⊆ {y | ε < F y} := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro α
    have hα := hy α (Set.mem_univ α)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hα.1, hα.2]
  have hB_ne0 : stdG ι B ≠ 0 := by
    rw [stdG, Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun α _ => (gaussianReal_Ioo_pos (y₀ α) hr).ne'
  have hB_real_pos : 0 < (stdG ι).real B :=
    ENNReal.toReal_pos hB_ne0 (MeasureTheory.measure_ne_top (stdG ι) B)
  have hle : ∫ y, B.indicator (fun _ => ε) y ∂stdG ι ≤ ∫ y, F y ∂stdG ι := by
    refine MeasureTheory.integral_mono ((integrable_const ε).indicator hB_meas) hint fun y => ?_
    by_cases hy : y ∈ B
    · simp only [Set.indicator, if_pos hy]
      exact le_of_lt (hB_sub hy)
    · simp only [Set.indicator, if_neg hy]
      exact hnn y
  rw [MeasureTheory.integral_indicator_const ε hB_meas, smul_eq_mul, hzero] at hle
  linarith [mul_pos hB_real_pos hε]

theorem E_rate (θ : ℝ) : (Y.X θ).E (fun s y => Y.rate (Y.J s) (Y.at' θ y)) = 0 := by
  have hheat : ∀ x, Y.heatOp (fun _ => 1) x = 0 := fun x => by
    have hlap : Y.lap (fun _ => 1) x = 0 := by
      simp only [Rot.lap]
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun α' _ => ?_
      have h0 : pd (some α') (fun _ : Option ι → ℝ => (1 : ℝ)) = fun _ => 0 :=
        funext (pd_const 1 (some α'))
      rw [h0, pd_const, mul_zero]
    rw [Rot.heatOp, pd_const, hlap, mul_zero, add_zero]
  have hdot : ∀ s x, Y.dot (Y.J s) (fun _ => 1) x = 0 := fun s x => by
    simp only [Rot.dot]
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun α' _ => ?_
    rw [pd_const, mul_zero]
  have hd : HasDerivAt (fun t => ∑ s, ∫ y, Real.exp (Y.J s (Y.at' t y)) ∂stdG ι)
      (∑ s, ∫ y, Real.exp (Y.J s (Y.at' θ y)) * Y.rate (Y.J s) (Y.at' θ y) ∂stdG ι) θ := by
    refine hasDerivAt_finset_sum Finset.univ fun s _ => ?_
    have h := Y.toRot.weighted_heat (Y.J_mild s) (reg_const 1) θ
    simpa only [mul_one, one_mul, hheat, hdot, add_zero, mul_zero] using h
  have hconst : (fun t => ∑ s, ∫ y, Real.exp (Y.J s (Y.at' t y)) ∂stdG ι) = fun _ => 1 := by
    ext t
    simp_rw [← Y.J_at t]
    exact (Y.X t).total
  rw [hconst] at hd
  have h0 := hd.unique (hasDerivAt_const θ (1 : ℝ))
  simpa only [Chain.E, Y.J_at θ] using h0

theorem cond_rate (θ : ℝ) {i : ℕ} (hi : i < Y.L) (y : ι → ℝ) :
    (Y.X θ).cond i (fun s y => Y.rate (Y.J s) (Y.at' θ y)) y =
      Y.rate (Y.G i) (Y.at' θ y) := by
  let X₀ := Y.X θ
  have hiX : i < X₀.L := by rw [Y.L_eq]; exact hi
  have h_rateJ_tame : Chain.TameS (fun s u => Y.rate (Y.J s) (Y.at' θ u)) := fun s =>
    Y.tame_at (Y.toRot.rate_tame (Y.J_mild s)) θ
  have h_rateG_tame : Tame (fun u => Y.rate (Y.G i) (Y.at' θ u)) :=
    Y.tame_at (Y.toRot.rate_tame (Y.G_mild i hi)) θ
  let e : (ι → ℝ) → ℝ := fun u =>
    X₀.cond i (fun s u => Y.rate (Y.J s) (Y.at' θ u)) u - Y.rate (Y.G i) (Y.at' θ u)
  have he_tame : Tame e := (X₀.cond_tame hiX h_rateJ_tame).sub h_rateG_tame
  have he_pre : ∀ u v, (∀ α, Y.lev α ≤ i → u α = v α) → e u = e v := by
    intro u v huv
    have hc : X₀.cond i (fun s u => Y.rate (Y.J s) (Y.at' θ u)) u =
        X₀.cond i (fun s u => Y.rate (Y.J s) (Y.at' θ u)) v :=
      X₀.cond_prefix hiX _ u v fun α hα => by rw [Y.lev_eq θ] at hα; exact huv α hα
    have hr : Y.rate (Y.G i) (Y.at' θ u) = Y.rate (Y.G i) (Y.at' θ v) :=
      Y.rate_G_prefix hi θ huv
    dsimp only [e]; rw [hc, hr]
  have he_preX : ∀ u v, (∀ α, X₀.lev α ≤ i → u α = v α) → e u = e v :=
    fun u v huv => he_pre u v fun α hα => huv α (by rwa [Y.lev_eq θ])
  let b : (Option ι → ℝ) → ℝ := fun x => e (affine (Y.projN θ) 0 x)
  have hb_tame : Tame b := he_tame.comp_affine (Y.projN θ) 0
  have hb_at0 : ∀ u, b (Y.at' θ u) = e u := fun u => by
    dsimp only [b]; rw [Y.affine_projN_at', Y.affine_N_M]
  have hb_pd_none : ∀ x, pd none b x = 0 := fun x => by
    refine pd_eq_zero_of_line_const (hb_tame.contDiff 1) fun t => ?_
    dsimp only [b]
    congr 1
    ext β
    simp [affine, projN, Fintype.sum_option]
  have hb_pre_at : ∀ t u v, (∀ α, Y.lev α ≤ i → u α = v α) →
      b (Y.at' t u) = b (Y.at' t v) := fun t u v huv => by
    dsimp only [b]
    rw [Y.affine_projN_at', Y.affine_projN_at']
    exact he_pre _ _ (Y.affine_N_prefix θ i (Y.affine_M_prefix t i huv))
  have hfun_eq : (fun t => ∑ s, ∫ u, Real.exp (Y.J s (Y.at' t u)) * b (Y.at' t u) ∂stdG ι) =
      (fun t => ∫ u, Real.exp (Y.G i (Y.at' t u)) * b (Y.at' t u) ∂stdG ι) := by
    ext t
    have hit : i < (Y.X t).L := by rw [Y.L_eq]; exact hi
    have h1 : (∑ s, ∫ u, Real.exp (Y.J s (Y.at' t u)) * b (Y.at' t u) ∂stdG ι) =
        (Y.X t).E (fun _ u => b (Y.at' t u)) := by
      simp only [Chain.E, Y.J_at t]
    rw [h1, E_prefix (Y.X t) hit (Y.tame_at hb_tame t)
      (fun u v huv => hb_pre_at t u v fun α hα => huv α (by rwa [Y.lev_eq t]))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [Y.g_eq t i hi u]
    rfl
  have hd_lhs : HasDerivAt
      (fun t => ∑ s, ∫ u, Real.exp (Y.J s (Y.at' t u)) * b (Y.at' t u) ∂stdG ι)
      (∑ s, ∫ u, Real.exp (Y.J s (Y.at' θ u)) * (b (Y.at' θ u) * Y.rate (Y.J s) (Y.at' θ u) +
        Y.heatOp b (Y.at' θ u) +
        2 * Rot.om (Y.at' θ u) * Y.dot (Y.J s) b (Y.at' θ u)) ∂stdG ι) θ :=
    hasDerivAt_finset_sum Finset.univ fun s _ =>
      Y.toRot.weighted_heat (Y.J_mild s) hb_tame θ
  have hd_rhs : HasDerivAt
      (fun t => ∫ u, Real.exp (Y.G i (Y.at' t u)) * b (Y.at' t u) ∂stdG ι)
      (∫ u, Real.exp (Y.G i (Y.at' θ u)) * (b (Y.at' θ u) * Y.rate (Y.G i) (Y.at' θ u) +
        Y.heatOp b (Y.at' θ u) +
        2 * Rot.om (Y.at' θ u) * Y.dot (Y.G i) b (Y.at' θ u)) ∂stdG ι) θ :=
    Y.toRot.weighted_heat (Y.G_mild i hi) hb_tame θ
  rw [← hfun_eq] at hd_rhs
  have hderiv_eq := hd_lhs.unique hd_rhs
  let ω : ℝ := Real.sin θ * Real.cos θ
  have hom : ∀ u, Rot.om (Y.at' θ u) = ω := fun u => by simp [ω, Rot.om, Rot.at', pt]
  have hba : (fun u => b (Y.at' θ u)) = e := funext hb_at0
  have h_heat_b : ∀ u, Y.heatOp b (Y.at' θ u) =
      ω * ∑ β, ∑ β', (Y.dir θ).A β β' * pd β (pd β' e) u := fun u => by
    simp only [Rot.heatOp, hb_pd_none, zero_add, hom, Y.lap_at hb_tame θ u, hba]
  have h_heat_b_tame : Tame (fun u => Y.heatOp b (Y.at' θ u)) := by
    simp_rw [h_heat_b]
    exact (Reg.sum Finset.univ fun β _ => Reg.sum Finset.univ fun β' _ =>
      ((he_tame.pd β').pd β).const_mul ((Y.dir θ).A β β')).const_mul ω
  have h_heat_b_preX : ∀ u v, (∀ α, X₀.lev α ≤ i → u α = v α) →
      Y.heatOp b (Y.at' θ u) = Y.heatOp b (Y.at' θ v) := fun u v huv => by
    simp_rw [h_heat_b]
    congr 1
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
    congr 1
    exact pd_prefix ((he_tame.pd β').contDiff 1) X₀.lev i
      (fun a c hac => pd_prefix (he_tame.contDiff 1) X₀.lev i he_preX β' hac) β huv
  have h_dot_J : ∀ s u, Y.dot (Y.J s) b (Y.at' θ u) =
      ∑ β, ∑ β', (Y.dir θ).A β β' * X₀.p β s u * pd β' e u := fun s u => by
    have hJ : (fun u => Y.J s (Y.at' θ u)) = X₀.J s := funext fun u => (Y.J_at θ s u).symm
    rw [Y.dot_at (Y.J_mild s).1 (hb_tame.contDiff 1) θ u, hJ, hba]
    rfl
  have h_dot_G : ∀ u, Y.dot (Y.G i) b (Y.at' θ u) =
      ∑ β, ∑ β', (Y.dir θ).A β β' * pd β (X₀.g i) u * pd β' e u := fun u => by
    have hG : (fun u => Y.G i (Y.at' θ u)) = X₀.g i := funext fun u => (Y.g_eq θ i hi u).symm
    rw [Y.dot_at (Y.G_mild i hi).1 (hb_tame.contDiff 1) θ u, hG, hba]
  have h_dot_J_tame : Chain.TameS (fun s u => 2 * Rot.om (Y.at' θ u) * Y.dot (Y.J s) b (Y.at' θ u)) :=
    fun s => by
      simp_rw [hom]
      exact (Y.tame_at (Y.toRot.dot_tame (Y.J_mild s) hb_tame) θ).const_mul (2 * ω)
  have h_dot_G_tame : Tame (fun u => 2 * Rot.om (Y.at' θ u) * Y.dot (Y.G i) b (Y.at' θ u)) := by
    simp_rw [hom]
    exact (Y.tame_at (Y.toRot.dot_tame (Y.G_mild i hi) hb_tame) θ).const_mul (2 * ω)
  have h_dot_G_preX : ∀ u v, (∀ α, X₀.lev α ≤ i → u α = v α) →
      2 * Rot.om (Y.at' θ u) * Y.dot (Y.G i) b (Y.at' θ u) =
        2 * Rot.om (Y.at' θ v) * Y.dot (Y.G i) b (Y.at' θ v) := fun u v huv => by
    simp_rw [hom, h_dot_G]
    congr 1
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
    rw [pd_prefix (X₀.mild i hiX).1 X₀.lev i (X₀.prefix_only i hiX) β huv,
      pd_prefix (he_tame.contDiff 1) X₀.lev i he_preX β' huv]
  have h_rateG_preX : ∀ u v, (∀ α, X₀.lev α ≤ i → u α = v α) →
      Y.rate (Y.G i) (Y.at' θ u) = Y.rate (Y.G i) (Y.at' θ v) :=
    fun u v huv => Y.rate_G_prefix hi θ fun α hα => huv α (by rwa [Y.lev_eq θ])
  have hLHS_split :
      (∑ s, ∫ u, Real.exp (Y.J s (Y.at' θ u)) * (b (Y.at' θ u) * Y.rate (Y.J s) (Y.at' θ u) +
        Y.heatOp b (Y.at' θ u) +
        2 * Rot.om (Y.at' θ u) * Y.dot (Y.J s) b (Y.at' θ u)) ∂stdG ι) =
      X₀.E (fun s u => e u * Y.rate (Y.J s) (Y.at' θ u)) +
        X₀.E (fun _ u => Y.heatOp b (Y.at' θ u)) +
        X₀.E (fun s u => 2 * Rot.om (Y.at' θ u) * Y.dot (Y.J s) b (Y.at' θ u)) := by
    have hE : (∑ s, ∫ u, Real.exp (Y.J s (Y.at' θ u)) *
        (b (Y.at' θ u) * Y.rate (Y.J s) (Y.at' θ u) + Y.heatOp b (Y.at' θ u) +
          2 * Rot.om (Y.at' θ u) * Y.dot (Y.J s) b (Y.at' θ u)) ∂stdG ι) =
        X₀.E (fun s u => (e u * Y.rate (Y.J s) (Y.at' θ u) + Y.heatOp b (Y.at' θ u)) +
          2 * Rot.om (Y.at' θ u) * Y.dot (Y.J s) b (Y.at' θ u)) := by
      simp only [Chain.E, X₀, Y.J_at θ, hb_at0]
    rw [hE, E_add X₀ (fun s => (he_tame.mul (h_rateJ_tame s)).add h_heat_b_tame) h_dot_J_tame,
      E_add X₀ (fun s => he_tame.mul (h_rateJ_tame s)) (fun _ => h_heat_b_tame)]
  have hRHS_split :
      (∫ u, Real.exp (Y.G i (Y.at' θ u)) * (b (Y.at' θ u) * Y.rate (Y.G i) (Y.at' θ u) +
        Y.heatOp b (Y.at' θ u) +
        2 * Rot.om (Y.at' θ u) * Y.dot (Y.G i) b (Y.at' θ u)) ∂stdG ι) =
      X₀.E (fun _ u => e u * Y.rate (Y.G i) (Y.at' θ u)) +
        X₀.E (fun _ u => Y.heatOp b (Y.at' θ u)) +
        X₀.E (fun _ u => 2 * Rot.om (Y.at' θ u) * Y.dot (Y.G i) b (Y.at' θ u)) := by
    have hE : (∫ u, Real.exp (Y.G i (Y.at' θ u)) *
        (b (Y.at' θ u) * Y.rate (Y.G i) (Y.at' θ u) + Y.heatOp b (Y.at' θ u) +
          2 * Rot.om (Y.at' θ u) * Y.dot (Y.G i) b (Y.at' θ u)) ∂stdG ι) =
        X₀.E (fun _ u => (e u * Y.rate (Y.G i) (Y.at' θ u) + Y.heatOp b (Y.at' θ u)) +
          2 * Rot.om (Y.at' θ u) * Y.dot (Y.G i) b (Y.at' θ u)) := by
      rw [E_prefix X₀ hiX (((he_tame.mul h_rateG_tame).add h_heat_b_tame).add h_dot_G_tame)]
      · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only [X₀]
        rw [hb_at0, Y.g_eq θ i hi u]
        rfl
      · intro u v huv
        rw [he_preX u v huv, h_rateG_preX u v huv, h_heat_b_preX u v huv, h_dot_G_preX u v huv]
    rw [hE, E_add X₀ (fun _ => (he_tame.mul h_rateG_tame).add h_heat_b_tame) (fun _ => h_dot_G_tame),
      E_add X₀ (fun _ => he_tame.mul h_rateG_tame) (fun _ => h_heat_b_tame)]
  have h_term3 :
      X₀.E (fun s u => 2 * Rot.om (Y.at' θ u) * Y.dot (Y.J s) b (Y.at' θ u)) =
        X₀.E (fun _ u => 2 * Rot.om (Y.at' θ u) * Y.dot (Y.G i) b (Y.at' θ u)) := by
    have hpd_g_tame : ∀ β, Tame (pd β (X₀.g i)) := fun β =>
      ((X₀.mild i hiX).2 β).mono (Finset.empty_subset Finset.univ)
    simp_rw [hom, h_dot_J, h_dot_G]
    rw [E_const_mul X₀ (2 * ω), E_const_mul X₀ (2 * ω)]
    congr 1
    rw [E_finset_sum X₀ Finset.univ (fun β _ s =>
        Reg.sum Finset.univ fun β' _ => ((X₀.tame_p β s).const_mul ((Y.dir θ).A β β')).mul (he_tame.pd β')),
      E_finset_sum X₀ Finset.univ (fun β _ _ =>
        Reg.sum Finset.univ fun β' _ => ((hpd_g_tame β).const_mul ((Y.dir θ).A β β')).mul (he_tame.pd β'))]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [E_finset_sum X₀ Finset.univ (fun β' _ s =>
        ((X₀.tame_p β s).const_mul ((Y.dir θ).A β β')).mul (he_tame.pd β')),
      E_finset_sum X₀ Finset.univ (fun β' _ _ =>
        ((hpd_g_tame β).const_mul ((Y.dir θ).A β β')).mul (he_tame.pd β'))]
    refine Finset.sum_congr rfl fun β' _ => ?_
    by_cases hβ' : X₀.lev β' ≤ i
    · by_cases hlev : X₀.lev β = X₀.lev β'
      · have hβ : X₀.lev β ≤ i := hlev ▸ hβ'
        let w : (ι → ℝ) → ℝ := fun u => (Y.dir θ).A β β' * pd β' e u
        have hw_tame : Tame w := (he_tame.pd β').const_mul ((Y.dir θ).A β β')
        have hw_pre : ∀ u v, (∀ α, X₀.lev α ≤ i → u α = v α) → w u = w v := fun u v huv => by
          dsimp only [w]
          rw [pd_prefix (he_tame.contDiff 1) X₀.lev i he_preX β' huv]
        have hrew : (fun s u => (Y.dir θ).A β β' * X₀.p β s u * pd β' e u) =
            fun s u => w u * X₀.p β s u := by
          ext s u; dsimp only [w]; ring
        rw [hrew, ← X₀.E_cond hiX (fun s => hw_tame.mul (X₀.tame_p β s))]
        congr 1; ext _ u
        rw [X₀.cond_pull w hw_pre (X₀.p β) u, X₀.cond_score hiX β hβ u]
        dsimp only [w]; ring
      · have hA0 : (Y.dir θ).A β β' = 0 := (Y.dir θ).block β β' hlev
        simp [hA0, Chain.E]
    · have hpd0 : ∀ u, pd β' e u = 0 := fun u =>
        pd_prefix_later (he_tame.contDiff 1) X₀.lev i he_preX hβ' u
      simp [hpd0, Chain.E]
  have h_term1 :
      X₀.E (fun s u => e u * Y.rate (Y.J s) (Y.at' θ u)) =
        X₀.E (fun _ u => e u * Y.rate (Y.G i) (Y.at' θ u)) := by
    rw [hLHS_split, hRHS_split, h_term3] at hderiv_eq
    linarith
  have h_term1' :
      X₀.E (fun _ u => e u * X₀.cond i (fun s u => Y.rate (Y.J s) (Y.at' θ u)) u) =
        X₀.E (fun _ u => e u * Y.rate (Y.G i) (Y.at' θ u)) := by
    rw [← h_term1, ← X₀.E_cond hiX (fun s => he_tame.mul (h_rateJ_tame s))]
    congr 1; ext _ u
    exact (X₀.cond_pull e he_preX (fun s u => Y.rate (Y.J s) (Y.at' θ u)) u).symm
  have hE_sq : X₀.E (fun _ u => e u ^ 2) = 0 := by
    have hfun : (fun (_ : σ) u => e u ^ 2) =
        fun _ u => e u * X₀.cond i (fun s u => Y.rate (Y.J s) (Y.at' θ u)) u -
          e u * Y.rate (Y.G i) (Y.at' θ u) := by
      ext _ u; dsimp only [e]; ring
    rw [hfun, E_sub X₀ (fun _ => he_tame.mul (X₀.cond_tame hiX h_rateJ_tame))
      (fun _ => he_tame.mul h_rateG_tame), h_term1', sub_self]
  have hσ : Nonempty σ := by
    by_contra h
    haveI : IsEmpty σ := not_nonempty_iff.mp h
    have htot := X₀.total
    simp at htot
  obtain ⟨s₀⟩ := hσ
  have hnn_int : ∀ s ∈ (Finset.univ : Finset σ),
      0 ≤ ∫ u, Real.exp (X₀.J s u) * e u ^ 2 ∂stdG ι := fun s _ =>
    MeasureTheory.integral_nonneg fun u => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hs0_zero : ∫ u, Real.exp (X₀.J s₀ u) * e u ^ 2 ∂stdG ι = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn_int).mp hE_sq s₀ (Finset.mem_univ s₀)
  have he_sq_tame : Tame (fun u => e u ^ 2) := by
    simpa only [sq] using he_tame.mul he_tame
  have hF_zero : Real.exp (X₀.J s₀ y) * e y ^ 2 = 0 :=
    eq_zero_of_integral_eq_zero
      ((Real.continuous_exp.comp (X₀.mild_J s₀).1.continuous).mul ((he_tame 0).1.pow 2))
      (fun u => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (X₀.integrable_E (fun _ => he_sq_tame) s₀) hs0_zero y
  have hey : e y = 0 := by
    rcases mul_eq_zero.mp hF_zero with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · exact sq_eq_zero_iff.mp h
  exact sub_eq_zero.mp hey

end SpinGlass.Flow
