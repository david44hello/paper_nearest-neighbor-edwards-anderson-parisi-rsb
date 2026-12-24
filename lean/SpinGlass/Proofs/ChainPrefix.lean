-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainBochner

/-! Integration by parts and the Bochner identity, for the law and its prefixes. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Chain
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)
variable {b : Fn ι σ} {v : ι → Fn ι σ} {i : ℕ}

private lemma tame_neg {f : (ι → ℝ) → ℝ} (hf : Tame f) : Tame (fun y => -f y) := by
  have h : (fun y => -f y) = (fun y => (0 : ℝ) - f y) := by ext y; ring
  rw [h]
  exact (reg_const 0).sub hf

private lemma tame_pd_g (hi : i < X.L) (α : ι) : Tame (pd α (X.g i)) := by
  obtain ⟨_, h⟩ := X.mild i hi
  exact (h α).mono (Finset.empty_subset Finset.univ)

private lemma pd_const (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun _ : ι → ℝ => c) y = 0 := by
  have hc : ContDiff ℝ 1 (fun _ : ι → ℝ => c) := (reg_const c : Tame _).contDiff 1
  have h := pd_comp_affine hc (fun _ _ : ι => (0 : ℝ)) (fun _ : ι => (0 : ℝ)) α y
  simpa using h

private lemma pd_neg {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (α : ι) (y : ι → ℝ) :
    pd α (fun y => -f y) y = -pd α f y := by
  have h : (fun y => -f y) = (fun y => (-1 : ℝ) * f y) := by ext y; ring
  have hc : ContDiff ℝ 1 (fun _ : ι → ℝ => (-1 : ℝ)) := (reg_const (-1 : ℝ) : Tame _).contDiff 1
  rw [h, pd_mul hc hf α y, pd_const]
  ring

private lemma pd_sub {f g : (ι → ℝ) → ℝ} (hf : Tame f) (hg : Tame g) (α : ι) (y : ι → ℝ) :
    pd α (fun y => f y - g y) y = pd α f y - pd α g y := by
  have h : (fun y => f y - g y) = (fun y => f y + -g y) := by ext y; ring
  rw [h, pd_add (hf.contDiff 1) ((tame_neg hg).contDiff 1) α y, pd_neg (hg.contDiff 1) α y]
  ring

private lemma pd_sum {κ : Type} [DecidableEq κ] (t : Finset κ) {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ k ∈ t, Tame (F k)) (α : ι) (y : ι → ℝ) :
    pd α (fun y => ∑ k ∈ t, F k y) y = ∑ k ∈ t, pd α (F k) y := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact pd_const 0 α y
  | insert a t ha ih =>
    have hFa : Tame (F a) := hF a (Finset.mem_insert_self a t)
    have hFt : Tame (fun y => ∑ k ∈ t, F k y) :=
      Reg.sum t (fun k hk => hF k (Finset.mem_insert_of_mem hk))
    have heq : (fun y => ∑ k ∈ insert a t, F k y) = (fun y => F a y + ∑ k ∈ t, F k y) := by
      ext z; exact Finset.sum_insert ha
    rw [heq, pd_add (hFa.contDiff 1) (hFt.contDiff 1) α y, Finset.sum_insert ha,
      ih (fun k hk => hF k (Finset.mem_insert_of_mem hk))]

private lemma cond_neg (f : Fn ι σ) (y : ι → ℝ) :
    X.cond i (fun s y => -f s y) y = -X.cond i f y := by
  have h : (fun s y => -f s y) = (fun s y => (-1 : ℝ) * f s y) := by ext s z; ring
  rw [h, X.cond_pull (fun _ => (-1 : ℝ)) (fun _ _ _ => rfl) f y]
  ring

private lemma cond_sub {b₁ b₂ : Fn ι σ} (hb₁ : TameS b₁) (hb₂ : TameS b₂) (y : ι → ℝ) :
    X.cond i (fun s y => b₁ s y - b₂ s y) y = X.cond i b₁ y - X.cond i b₂ y := by
  have h : (fun s y => b₁ s y - b₂ s y) = (fun s y => b₁ s y + -b₂ s y) := by ext s z; ring
  rw [h, X.cond_add hb₁ (fun s => tame_neg (hb₂ s)) y, X.cond_neg b₂ y]
  ring

private lemma cond_sum {κ : Type} [DecidableEq κ] (t : Finset κ) {f : κ → Fn ι σ}
    (hf : ∀ k ∈ t, TameS (f k)) (y : ι → ℝ) :
    X.cond i (fun s y => ∑ k ∈ t, f k s y) y = ∑ k ∈ t, X.cond i (f k) y := by
  induction t using Finset.induction_on with
  | empty => simp [Chain.cond]
  | insert a t ha ih =>
    have hfa : TameS (f a) := hf a (Finset.mem_insert_self a t)
    have hft : TameS (fun s y => ∑ k ∈ t, f k s y) :=
      fun s => Reg.sum t (fun k hk => hf k (Finset.mem_insert_of_mem hk) s)
    have heq : (fun s y => ∑ k ∈ insert a t, f k s y) =
        (fun s y => f a s y + ∑ k ∈ t, f k s y) := by
      ext s z; exact Finset.sum_insert ha
    rw [heq, X.cond_add hfa hft y, Finset.sum_insert ha,
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

private lemma cond_self_of_prefix (hi : i < X.L) {f : (ι → ℝ) → ℝ}
    (hf : ∀ y z, (∀ γ, X.lev γ ≤ i → y γ = z γ) → f y = f z) (y : ι → ℝ) :
    X.cond i (fun _ => f) y = f y := by
  have h : (fun (_ : σ) y => f y) = (fun _ y => f y * (1 : ℝ)) := by ext _ z; ring
  rw [h, X.cond_pull f hf (fun _ _ => (1 : ℝ)) y, X.cond_one hi y, mul_one]

private lemma splice_eq_affine (y z : ι → ℝ) :
    X.splice i y z =
      affine (fun β γ => if β = γ then (if X.lev γ ≤ i then 0 else 1) else 0)
        (fun γ => if X.lev γ ≤ i then y γ else 0) z := by
  ext γ
  simp only [Chain.splice, affine]
  rw [Finset.sum_eq_single γ]
  · by_cases hγ : X.lev γ ≤ i <;> simp [hγ]
  · intro β _ hβ
    simp [hβ]
  · intro h
    exact absurd (Finset.mem_univ γ) h

private lemma pd_comp_splice_later {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {α : ι} (hα : ¬ X.lev α ≤ i) (y z : ι → ℝ) :
    pd α (fun z => f (X.splice i y z)) z = pd α f (X.splice i y z) := by
  have hfun : (fun z => f (X.splice i y z)) =
      (fun z => f (affine (fun β γ => if β = γ then (if X.lev γ ≤ i then 0 else 1) else 0)
        (fun γ => if X.lev γ ≤ i then y γ else 0) z)) := by
    ext w; rw [X.splice_eq_affine]
  rw [hfun, pd_comp_affine hf]
  rw [Finset.sum_eq_single α]
  · rw [if_pos rfl, if_neg hα, one_mul, ← X.splice_eq_affine y z]
  · intro γ _ hγ
    simp [Ne.symm hγ]
  · intro h
    exact absurd (Finset.mem_univ α) h

private lemma tame_comp_splice {f : (ι → ℝ) → ℝ} (hf : Tame f) (y : ι → ℝ) :
    Tame (fun z => f (X.splice i y z)) := by
  have hfun : (fun z => f (X.splice i y z)) =
      (fun z => f (affine (fun β γ => if β = γ then (if X.lev γ ≤ i then 0 else 1) else 0)
        (fun γ => if X.lev γ ≤ i then y γ else 0) z)) := by
    ext w; rw [X.splice_eq_affine]
  rw [hfun]
  exact hf.comp_affine _ _

private lemma cond_Dstar_later (hv : ∀ α, TameS (v α)) {α : ι} (hα : ¬ X.lev α ≤ i) (y : ι → ℝ) :
    X.cond i (fun s y => -pd α (v α s) y + y α * v α s y - X.p α s y * v α s y) y = 0 := by
  simp only [Chain.cond]
  suffices hzero : ∀ s : σ,
      ∫ z, Real.exp (X.J s (X.splice i y z)) *
        (-pd α (v α s) (X.splice i y z) + X.splice i y z α * v α s (X.splice i y z) -
          X.p α s (X.splice i y z) * v α s (X.splice i y z)) ∂stdG ι = 0 by
    simp [hzero]
  intro s
  let f : (ι → ℝ) → ℝ := fun x => Real.exp (X.J s x) * v α s x
  have hf : Tame f := (X.mild_J s).exp_tame.mul (hv α s)
  let Φ : (ι → ℝ) → ℝ := fun z => f (X.splice i y z)
  have hΦ : Tame Φ := X.tame_comp_splice hf y
  have hpd_f : ∀ x, pd α f x =
      Real.exp (X.J s x) * (X.p α s x * v α s x + pd α (v α s) x) := by
    intro x
    have h1 := pd_mul ((X.mild_J s).exp_tame.contDiff 1) ((hv α s).contDiff 1) α x
    have h2 := pd_exp ((X.mild_J s).contDiff 1) α x
    dsimp only [f]
    rw [h1, h2]
    simp only [Chain.p]
    ring
  have hpd_Φ : ∀ z, pd α Φ z =
      Real.exp (X.J s (X.splice i y z)) *
        (X.p α s (X.splice i y z) * v α s (X.splice i y z) + pd α (v α s) (X.splice i y z)) := by
    intro z
    dsimp only [Φ]
    rw [X.pd_comp_splice_later (hf.contDiff 1) hα y z, hpd_f]
  have heq : (fun z => Real.exp (X.J s (X.splice i y z)) *
        (-pd α (v α s) (X.splice i y z) + X.splice i y z α * v α s (X.splice i y z) -
          X.p α s (X.splice i y z) * v α s (X.splice i y z))) =
      (fun z => z α * Φ z - pd α Φ z) := by
    ext z
    have hsp : X.splice i y z α = z α := by simp only [Chain.splice, if_neg hα]
    rw [hpd_Φ z, hsp]
    dsimp only [Φ, f]
    ring
  rw [heq, integral_sub (Tame.integrable ((reg_coord (Finset.mem_univ α)).mul hΦ))
    (Tame.integrable (hΦ.pd α)), Tame.ibp hΦ α, sub_self]

/-- `E_i D* v` is the prefix adjoint of `P_i v`. -/
theorem cond_Dstar (hi : i < X.L) (hv : ∀ α, TameS (v α)) (s : σ) (y : ι → ℝ) :
    X.cond i (X.Dstar v) y = ∑ α, (-pd α (X.P i v α s) y + y α * X.P i v α s y -
      pd α (X.g i) y * X.P i v α s y) := by
  have hterm : ∀ α ∈ (Finset.univ : Finset ι),
      TameS (fun s y => -pd α (v α s) y + y α * v α s y - X.p α s y * v α s y) := by
    intro α _ s'
    exact ((tame_neg ((hv α s').pd α)).add
      ((reg_coord (Finset.mem_univ α)).mul (hv α s'))).sub
      ((X.tame_p α s').mul (hv α s'))
  change X.cond i (fun s y => ∑ α, (-pd α (v α s) y + y α * v α s y - X.p α s y * v α s y)) y = _
  rw [X.cond_sum Finset.univ hterm y]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases hα : X.lev α ≤ i
  · have hP : X.P i v α s = X.cond i (v α) := by
      ext z; simp only [Chain.P, if_pos hα]
    rw [hP]
    have ht1 : TameS (fun s' y => -pd α (v α s') y) := fun s' => tame_neg ((hv α s').pd α)
    have ht2 : TameS (fun s' y => y α * v α s' y) :=
      fun s' => (reg_coord (Finset.mem_univ α)).mul (hv α s')
    have ht3 : TameS (fun s' y => X.p α s' y * v α s' y) :=
      fun s' => (X.tame_p α s').mul (hv α s')
    rw [X.cond_sub (fun s' => (ht1 s').add (ht2 s')) ht3 y,
      X.cond_add ht1 ht2 y, X.cond_neg (fun s' => pd α (v α s')) y,
      X.cond_pull (fun z => z α) (fun y' z' hyz => hyz α hα) (v α) y]
    have hcomm : (fun s' y => X.p α s' y * v α s' y) = (fun s' y => v α s' y * X.p α s' y) := by
      ext s' z; ring
    rw [hcomm, X.pd_cond hi (hv α) α hα y]
    ring
  · have hP : X.P i v α s = fun _ => 0 := by
      ext z; simp only [Chain.P, if_neg hα]
    rw [hP, pd_const, X.cond_Dstar_later hv hα y]
    ring

private lemma nonempty_sigma (X : Chain ι σ) : Nonempty σ := by
  by_contra h
  haveI : IsEmpty σ := not_nonempty_iff.mp h
  have h0 := X.total
  simp [Fintype.sum_empty] at h0

private lemma E_add {b₁ b₂ : Fn ι σ} (hb₁ : TameS b₁) (hb₂ : TameS b₂) :
    X.E (fun s y => b₁ s y + b₂ s y) = X.E b₁ + X.E b₂ := by
  simp only [Chain.E, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (fun y => Real.exp (X.J s y) * (b₁ s y + b₂ s y)) =
      (fun y => Real.exp (X.J s y) * b₁ s y + Real.exp (X.J s y) * b₂ s y) := by
    ext y; ring
  rw [h, integral_add (X.integrable_E hb₁ s) (X.integrable_E hb₂ s)]

private lemma E_sub {b₁ b₂ : Fn ι σ} (hb₁ : TameS b₁) (hb₂ : TameS b₂) :
    X.E (fun s y => b₁ s y - b₂ s y) = X.E b₁ - X.E b₂ := by
  simp only [Chain.E, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (fun y => Real.exp (X.J s y) * (b₁ s y - b₂ s y)) =
      (fun y => Real.exp (X.J s y) * b₁ s y - Real.exp (X.J s y) * b₂ s y) := by
    ext y; ring
  rw [h, integral_sub (X.integrable_E hb₁ s) (X.integrable_E hb₂ s)]

private lemma E_sum {κ : Type} [DecidableEq κ] (t : Finset κ) {f : κ → Fn ι σ}
    (hf : ∀ k ∈ t, TameS (f k)) :
    X.E (fun s y => ∑ k ∈ t, f k s y) = ∑ k ∈ t, X.E (f k) := by
  induction t using Finset.induction_on with
  | empty => simp [Chain.E]
  | insert a t ha ih =>
    have hfa : TameS (f a) := hf a (Finset.mem_insert_self a t)
    have hft : TameS (fun s y => ∑ k ∈ t, f k s y) :=
      fun s => Reg.sum t (fun k hk => hf k (Finset.mem_insert_of_mem hk) s)
    have heq : (fun s y => ∑ k ∈ insert a t, f k s y) =
        (fun s y => f a s y + ∑ k ∈ t, f k s y) := by
      ext s y; exact Finset.sum_insert ha
    rw [heq, X.E_add hfa hft, Finset.sum_insert ha,
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

private def DstarP (i : ℕ) (u : ι → (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ α, (-pd α (u α) y + y α * u α y - pd α (X.g i) y * u α y)

private lemma DstarP_tame (hi : i < X.L) {u : ι → (ι → ℝ) → ℝ} (hu : ∀ β, Tame (u β)) :
    Tame (X.DstarP i u) :=
  Reg.sum Finset.univ fun β _ =>
    ((tame_neg ((hu β).pd β)).add ((reg_coord (Finset.mem_univ β)).mul (hu β))).sub
      ((X.tame_pd_g hi β).mul (hu β))

private lemma prefix_adjoint (hi : i < X.L) {u : ι → (ι → ℝ) → ℝ}
    (hu_tame : ∀ α, Tame (u α))
    (hu_pref : ∀ α y z, (∀ γ, X.lev γ ≤ i → y γ = z γ) → u α y = u α z)
    (hu_cut : ∀ α, ¬ X.lev α ≤ i → ∀ y, u α y = 0)
    {b : (ι → ℝ) → ℝ} (hb_tame : Tame b)
    (hb_pref : ∀ y z, (∀ γ, X.lev γ ≤ i → y γ = z γ) → b y = b z) :
    X.E (fun _ y => X.DstarP i u y * b y) = X.E (fun _ y => ∑ α, u α y * pd α b y) := by
  obtain ⟨s₀⟩ := X.nonempty_sigma
  let vu : ι → Fn ι σ := fun α _ => u α
  have hvu : ∀ α, TameS (vu α) := fun α _ => hu_tame α
  have hP : ∀ α, X.P i vu α s₀ = u α := by
    intro α
    ext y
    by_cases hα : X.lev α ≤ i
    · simp only [Chain.P, if_pos hα]
      exact X.cond_self_of_prefix hi (hu_pref α) y
    · simp only [Chain.P, if_neg hα]
      exact (hu_cut α hα y).symm
  have hDstarP : ∀ y, X.cond i (X.Dstar vu) y = X.DstarP i u y := by
    intro y
    rw [X.cond_Dstar hi hvu s₀ y]
    simp only [DstarP, hP]
  have hcb : ∀ y, X.cond i (fun _ => b) y = b y := X.cond_self_of_prefix hi hb_pref
  have hmul := X.E_cond_mul hi (fun _ => hb_tame) (X.Dstar_tame hvu)
  have hlhs : X.E (fun _ y => X.DstarP i u y * b y) = X.E (fun s y => X.Dstar vu s y * b y) := by
    have h1 : (fun (_ : σ) y => X.DstarP i u y * b y) =
        (fun _ y => X.cond i (fun _ => b) y * X.cond i (X.Dstar vu) y) := by
      ext _ y; rw [hcb y, hDstarP y]; ring
    have h2 : (fun s y => X.Dstar vu s y * b y) =
        (fun s y => X.cond i (fun _ => b) y * X.Dstar vu s y) := by
      ext s y; rw [hcb y]; ring
    rw [h1, h2, hmul]
  rw [hlhs]
  simp only [Chain.E]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact X.Dstar_adjoint hvu (fun _ => hb_tame) s

private lemma pd_DstarP (hi : i < X.L) {u : ι → (ι → ℝ) → ℝ} (hu : ∀ β, Tame (u β))
    (α : ι) (y : ι → ℝ) :
    pd α (X.DstarP i u) y =
      X.DstarP i (fun β => pd α (u β)) y + u α y - ∑ β, X.B i α β y * u β y := by
  have hterm : ∀ β ∈ (Finset.univ : Finset ι),
      Tame (fun z => -pd β (u β) z + z β * u β z - pd β (X.g i) z * u β z) := by
    intro β _
    exact ((tame_neg ((hu β).pd β)).add ((reg_coord (Finset.mem_univ β)).mul (hu β))).sub
      ((X.tame_pd_g hi β).mul (hu β))
  change pd α (fun z => ∑ β, (-pd β (u β) z + z β * u β z - pd β (X.g i) z * u β z)) y = _
  rw [pd_sum Finset.univ hterm α y]
  have hpiece : ∀ β : ι,
      pd α (fun z => -pd β (u β) z + z β * u β z - pd β (X.g i) z * u β z) y =
        (-pd β (pd α (u β)) y + y β * pd α (u β) y - pd β (X.g i) y * pd α (u β) y) +
          (if α = β then u β y else 0) - X.B i α β y * u β y := by
    intro β
    have ht1 : Tame (fun z => -pd β (u β) z) := tame_neg ((hu β).pd β)
    have ht2 : Tame (fun z => z β * u β z) := (reg_coord (Finset.mem_univ β)).mul (hu β)
    have ht3 : Tame (fun z => pd β (X.g i) z * u β z) := (X.tame_pd_g hi β).mul (hu β)
    rw [pd_sub (ht1.add ht2) ht3 α y,
      pd_add (ht1.contDiff 1) (ht2.contDiff 1) α y,
      pd_neg (((hu β).pd β).contDiff 1) α y,
      pd_mul ((reg_coord (Finset.mem_univ β)).contDiff 1) ((hu β).contDiff 1) α y,
      pd_coord α β y,
      pd_mul ((X.tame_pd_g hi β).contDiff 1) ((hu β).contDiff 1) α y,
      pd_comm ((hu β).contDiff 2) α β]
    simp only [Chain.B]
    by_cases hαβ : α = β <;> simp [hαβ] <;> ring
  simp_rw [hpiece]
  have hdiag : (∑ β : ι, if α = β then u β y else 0) = u α y := by
    rw [Finset.sum_eq_single α]
    · rw [if_pos rfl]
    · intro β _ hβ; exact if_neg (Ne.symm hβ)
    · intro h; exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hdiag]
  rfl

theorem bochner_prefix (hi : i < X.L) (hv : ∀ α, TameS (v α)) :
    X.E (fun _ y => X.cond i (X.Dstar v) y ^ 2) =
      X.E (fun s y => ∑ α, ∑ β, pd α (X.P i v β s) y * pd β (X.P i v α s) y) +
      X.E (fun s y => ∑ α, X.P i v α s y ^ 2) -
      X.E (fun s y => ∑ α, ∑ β, X.B i α β y * X.P i v α s y * X.P i v β s y) := by
  obtain ⟨s₀⟩ := X.nonempty_sigma
  let u : ι → (ι → ℝ) → ℝ := fun α y => if X.lev α ≤ i then X.cond i (v α) y else 0
  have hu_tame : ∀ α, Tame (u α) := by
    intro α
    by_cases hα : X.lev α ≤ i
    · have h : u α = X.cond i (v α) := by ext y; simp only [u, if_pos hα]
      rw [h]; exact X.cond_tame hi (hv α)
    · have h : u α = fun _ => 0 := by ext y; simp only [u, if_neg hα]
      rw [h]; exact reg_const 0
  have hu_pref : ∀ α y z, (∀ γ, X.lev γ ≤ i → y γ = z γ) → u α y = u α z := by
    intro α y z hyz
    by_cases hα : X.lev α ≤ i
    · simp only [u, if_pos hα]; exact X.cond_prefix hi (v α) y z hyz
    · simp only [u, if_neg hα]
  have hu_cut : ∀ α, ¬ X.lev α ≤ i → ∀ y, u α y = 0 := by
    intro α hα y; simp only [u, if_neg hα]
  have hw_eq : ∀ y, X.cond i (X.Dstar v) y = X.DstarP i u y := by
    intro y
    rw [X.cond_Dstar hi hv s₀ y]
    rfl
  have hw_tame : Tame (X.DstarP i u) := by
    have h : X.DstarP i u = X.cond i (X.Dstar v) := by ext y; exact (hw_eq y).symm
    rw [h]; exact X.cond_tame hi (X.Dstar_tame hv)
  have hw_pref : ∀ y z, (∀ γ, X.lev γ ≤ i → y γ = z γ) → X.DstarP i u y = X.DstarP i u z := by
    intro y z hyz
    rw [← hw_eq y, ← hw_eq z]
    exact X.cond_prefix hi (X.Dstar v) y z hyz
  have hstep1 : X.E (fun _ y => X.cond i (X.Dstar v) y ^ 2) =
      X.E (fun _ y => ∑ α, u α y * pd α (X.DstarP i u) y) := by
    have hsq : (fun (_ : σ) y => X.cond i (X.Dstar v) y ^ 2) =
        (fun _ y => X.DstarP i u y * X.DstarP i u y) := by
      ext _ y; rw [hw_eq y]; ring
    rw [hsq]
    exact X.prefix_adjoint hi hu_tame hu_pref hu_cut hw_tame hw_pref
  have hstep2 : (fun (_ : σ) y => ∑ α, u α y * pd α (X.DstarP i u) y) =
      (fun _ y => (∑ α, X.DstarP i (fun β => pd α (u β)) y * u α y) +
        (∑ α, u α y ^ 2) - (∑ α, ∑ β, X.B i α β y * u α y * u β y)) := by
    ext _ y
    have h1 : ∀ α : ι, u α y * pd α (X.DstarP i u) y =
        X.DstarP i (fun β => pd α (u β)) y * u α y + u α y ^ 2 -
          ∑ β, X.B i α β y * u α y * u β y := by
      intro α
      rw [X.pd_DstarP hi hu_tame α y, mul_sub, mul_add, Finset.mul_sum]
      have hmul_sum : (∑ β, u α y * (X.B i α β y * u β y)) =
          ∑ β, X.B i α β y * u α y * u β y :=
        Finset.sum_congr rfl fun β _ => by ring
      rw [hmul_sum]
      ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hpd_u_pref : ∀ α β y z, (∀ γ, X.lev γ ≤ i → y γ = z γ) → pd α (u β) y = pd α (u β) z := by
    intro α β y z hyz
    by_cases hβ : X.lev β ≤ i
    · have huβ : u β = X.cond i (v β) := by ext w; simp only [u, if_pos hβ]
      rw [huβ]
      by_cases hα : X.lev α ≤ i
      · rw [X.pd_cond hi (hv β) α hα y, X.pd_cond hi (hv β) α hα z,
          X.cond_prefix hi (fun s => pd α (v β s)) y z hyz,
          X.cond_prefix hi (fun s y => v β s y * X.p α s y) y z hyz,
          X.cond_prefix hi (v β) y z hyz,
          ← X.cond_score hi α hα y, ← X.cond_score hi α hα z,
          X.cond_prefix hi (X.p α) y z hyz]
      · have hα' : i < X.lev α := by omega
        rw [X.pd_cond_later hi (v β) α hα' y, X.pd_cond_later hi (v β) α hα' z]
    · have huβ : u β = fun _ => 0 := by ext w; simp only [u, if_neg hβ]
      rw [huβ, pd_const, pd_const]
  have hpd_u_cut : ∀ α β, ¬ X.lev β ≤ i → ∀ y, pd α (u β) y = 0 := by
    intro α β hβ y
    have huβ : u β = fun _ => 0 := by ext w; simp only [u, if_neg hβ]
    rw [huβ, pd_const]
  have hpiece1 : X.E (fun _ y => ∑ α, X.DstarP i (fun β => pd α (u β)) y * u α y) =
      X.E (fun _ y => ∑ α, ∑ β, pd α (u β) y * pd β (u α) y) := by
    have htL : ∀ α ∈ (Finset.univ : Finset ι),
        TameS (fun (_ : σ) y => X.DstarP i (fun β => pd α (u β)) y * u α y) :=
      fun α _ _ => (X.DstarP_tame hi (fun β => (hu_tame β).pd α)).mul (hu_tame α)
    have htR : ∀ α ∈ (Finset.univ : Finset ι),
        TameS (fun (_ : σ) y => ∑ β, pd α (u β) y * pd β (u α) y) :=
      fun α _ _ => Reg.sum Finset.univ fun β _ => ((hu_tame β).pd α).mul ((hu_tame α).pd β)
    rw [X.E_sum Finset.univ htL, X.E_sum Finset.univ htR]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact X.prefix_adjoint hi (fun β => (hu_tame β).pd α) (hpd_u_pref α) (hpd_u_cut α)
      (hu_tame α) (hu_pref α)
  have ht1 : TameS (fun (_ : σ) y => ∑ α, X.DstarP i (fun β => pd α (u β)) y * u α y) :=
    fun _ => Reg.sum Finset.univ fun α _ =>
      (X.DstarP_tame hi (fun β => (hu_tame β).pd α)).mul (hu_tame α)
  have ht2 : TameS (fun (_ : σ) y => ∑ α, u α y ^ 2) := fun _ =>
    Reg.sum Finset.univ fun α _ => by
      have h : (fun y => u α y ^ 2) = (fun y => u α y * u α y) := by ext y; ring
      rw [h]; exact (hu_tame α).mul (hu_tame α)
  have ht12 : TameS (fun (_ : σ) y =>
      (∑ α, X.DstarP i (fun β => pd α (u β)) y * u α y) + (∑ α, u α y ^ 2)) :=
    fun s => (ht1 s).add (ht2 s)
  have ht3 : TameS (fun (_ : σ) y => ∑ α, ∑ β, X.B i α β y * u α y * u β y) := fun _ =>
    Reg.sum Finset.univ fun α _ => Reg.sum Finset.univ fun β _ =>
      (((X.tame_pd_g hi β).pd α).mul (hu_tame α)).mul (hu_tame β)
  rw [hstep1, hstep2, X.E_sub ht12 ht3, X.E_add ht1 ht2, hpiece1]
  rfl

end SpinGlass.Chain
