-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainPrefix
public import CslibFrontier.Foundations.Probability.Gaussian.PolynomialDense

/-! Density of the images of tame functions, and the dual form of the inequality. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Chain

section Helpers
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma pd_const (c : ℝ) (α : ι) (y : ι → ℝ) : pd α (fun _ => c) y = 0 := by
  simp [pd]

private lemma pd_const_mul {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun y => c * f y) y = c * pd α f y := by
  rw [pd_mul contDiff_const hf, pd_const]
  ring

private lemma pd_sub {f g : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (α : ι) (y : ι → ℝ) : pd α (fun y => f y - g y) y = pd α f y - pd α g y := by
  have h : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := by ext y; ring
  rw [h, pd_add hf (contDiff_const.mul hg), pd_const_mul hg]
  ring

private lemma tame_sq {f : (ι → ℝ) → ℝ} (hf : Tame f) : Tame (fun y => f y ^ 2) := by
  simpa [sq] using hf.mul hf

private lemma tame_pow_coord (β : ι) (k : ℕ) : Tame (fun y : ι → ℝ => y β ^ k) := by
  induction k with
  | zero => simpa using reg_const (W := Finset.univ) (1 : ℝ)
  | succ k ih =>
    have h : (fun y : ι → ℝ => y β ^ (k + 1)) = fun y => y β ^ k * y β := by
      ext y; rw [pow_succ]
    rw [h]
    exact ih.mul (reg_coord (Finset.mem_univ β))

private lemma tame_prod (S : Finset ι) (F : ι → (ι → ℝ) → ℝ)
    (hF : ∀ β ∈ S, Tame (F β)) : Tame (fun y => ∏ β ∈ S, F β y) := by
  revert hF
  refine Finset.induction_on S ?_ ?_
  · intro _
    simpa using reg_const (W := Finset.univ) (1 : ℝ)
  · intro β S hβ ih hF
    have h : (fun y => ∏ γ ∈ insert β S, F γ y) = fun y => F β y * ∏ γ ∈ S, F γ y := by
      ext y; exact Finset.prod_insert hβ
    rw [h]
    exact (hF β (Finset.mem_insert_self β S)).mul
      (ih fun γ hγ => hF γ (Finset.mem_insert_of_mem hγ))

private def monom (s : ι → ℕ) (y : ι → ℝ) : ℝ := ∏ β : ι, y β ^ s β

private lemma tame_monom (s : ι → ℕ) : Tame (monom s) :=
  tame_prod Finset.univ (fun β y => y β ^ s β) fun β _ => tame_pow_coord β (s β)

private lemma tame_eval (p : MvPolynomial ι ℝ) : Tame (fun y => MvPolynomial.eval y p) := by
  refine MvPolynomial.induction_on' p ?_ ?_
  · intro u a
    have hEq : (fun y : ι → ℝ => MvPolynomial.eval y (MvPolynomial.monomial u a)) =
        fun y => a * monom (fun β => u β) y := by
      ext y
      rw [MvPolynomial.eval_monomial,
        Finsupp.prod_fintype u (fun β k => y β ^ k) (fun β => pow_zero (y β))]
      rfl
    rw [hEq]
    exact (tame_monom (fun β => u β)).const_mul a
  · intro p₁ p₂ hp₁ hp₂
    have hEq : (fun y : ι → ℝ => MvPolynomial.eval y (p₁ + p₂)) =
        fun y => MvPolynomial.eval y p₁ + MvPolynomial.eval y p₂ := by
      ext y; exact map_add (MvPolynomial.eval y) p₁ p₂
    rw [hEq]
    exact hp₁.add hp₂

private lemma pd_pow_coord_self (α : ι) (k : ℕ) (y : ι → ℝ) :
    pd α (fun y => y α ^ (k + 1)) y = (k + 1 : ℝ) * y α ^ k := by
  induction k with
  | zero => simp [pd_coord]
  | succ k ih =>
    have h : (fun y : ι → ℝ => y α ^ (k + 2)) = fun y => y α ^ (k + 1) * y α := by
      ext y; ring
    rw [h, pd_mul ((tame_pow_coord α (k + 1)).contDiff 1)
      ((reg_coord (Finset.mem_univ α)).contDiff 1), ih, pd_coord]
    simp
    ring

private lemma pd_pow_coord_ne {α β : ι} (h : α ≠ β) (k : ℕ) (y : ι → ℝ) :
    pd α (fun y => y β ^ k) y = 0 := by
  induction k with
  | zero => simpa using pd_const (1 : ℝ) α y
  | succ k ih =>
    have hEq : (fun y : ι → ℝ => y β ^ (k + 1)) = fun y => y β ^ k * y β := by
      ext y; ring
    rw [hEq, pd_mul ((tame_pow_coord β k).contDiff 1)
      ((reg_coord (Finset.mem_univ β)).contDiff 1), ih, pd_coord]
    simp [h]

private lemma pd_prod_of_not_mem (S : Finset ι) (s : ι → ℕ) {α : ι} (hα : α ∉ S) (y : ι → ℝ) :
    pd α (fun y => ∏ β ∈ S, y β ^ s β) y = 0 := by
  revert hα
  refine Finset.induction_on S ?_ ?_
  · intro _
    simpa using pd_const (1 : ℝ) α y
  · intro β S hβ ih hα
    have hne : α ≠ β := fun heq => hα (heq ▸ Finset.mem_insert_self β S)
    have hα' : α ∉ S := fun hm => hα (Finset.mem_insert_of_mem hm)
    have hEq : (fun y : ι → ℝ => ∏ γ ∈ insert β S, y γ ^ s γ) =
        fun y => y β ^ s β * ∏ γ ∈ S, y γ ^ s γ := by
      ext y; exact Finset.prod_insert hβ
    rw [hEq, pd_mul ((tame_pow_coord β (s β)).contDiff 1)
      ((tame_prod S (fun γ y => y γ ^ s γ) fun γ _ => tame_pow_coord γ (s γ)).contDiff 1),
      pd_pow_coord_ne hne, ih hα']
    ring

private lemma pd_monom_zero (s : ι → ℕ) (α : ι) (hs : s α = 0) (y : ι → ℝ) :
    pd α (monom s) y = 0 := by
  have hEq : monom s = fun y => ∏ β ∈ Finset.univ.erase α, y β ^ s β := by
    ext y
    unfold monom
    rw [← Finset.mul_prod_erase Finset.univ (fun β => y β ^ s β) (Finset.mem_univ α), hs]
    simp
  rw [hEq]
  exact pd_prod_of_not_mem (Finset.univ.erase α) s (by simp) y

private lemma pd_monom_succ (s : ι → ℕ) (α : ι) (k : ℕ) (hs : s α = k + 1) (y : ι → ℝ) :
    pd α (monom s) y = (k + 1 : ℝ) * monom (Function.update s α k) y := by
  have hEq : monom s = fun y => y α ^ (k + 1) * ∏ β ∈ Finset.univ.erase α, y β ^ s β := by
    ext y
    unfold monom
    rw [← Finset.mul_prod_erase Finset.univ (fun β => y β ^ s β) (Finset.mem_univ α), hs]
  have hEq2 : monom (Function.update s α k) y =
      y α ^ k * ∏ β ∈ Finset.univ.erase α, y β ^ s β := by
    unfold monom
    rw [← Finset.mul_prod_erase Finset.univ
      (fun β => y β ^ Function.update s α k β) (Finset.mem_univ α)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun β hβ => ?_
    have hne : β ≠ α := (Finset.mem_erase.mp hβ).1
    simp [hne]
  rw [hEq, pd_mul ((tame_pow_coord α (k + 1)).contDiff 1)
    ((tame_prod _ (fun β y => y β ^ s β) fun β _ => tame_pow_coord β (s β)).contDiff 1),
    pd_pow_coord_self, pd_prod_of_not_mem _ _ (by simp), hEq2]
  ring

private lemma mul_pd_monom (s : ι → ℕ) (α : ι) (y : ι → ℝ) :
    y α * pd α (monom s) y = (s α : ℝ) * monom s y := by
  cases hk : s α with
  | zero =>
    rw [pd_monom_zero s α hk]
    simp
  | succ k =>
    rw [pd_monom_succ s α k hk]
    have hmul : y α * monom (Function.update s α k) y = monom s y := by
      unfold monom
      rw [← Finset.mul_prod_erase Finset.univ
          (fun β => y β ^ Function.update s α k β) (Finset.mem_univ α),
        ← Finset.mul_prod_erase Finset.univ (fun β => y β ^ s β) (Finset.mem_univ α)]
      simp only [Function.update_self]
      rw [← mul_assoc, ← pow_succ', ← hk]
      congr 1
      refine Finset.prod_congr rfl fun β hβ => ?_
      have hne : β ≠ α := (Finset.mem_erase.mp hβ).1
      simp [hne]
    push_cast
    calc
      y α * (((k : ℝ) + 1) * monom (Function.update s α k) y)
        = ((k : ℝ) + 1) * (y α * monom (Function.update s α k) y) := by ring
      _ = ((k : ℝ) + 1) * monom s y := by rw [hmul]

private lemma pd_pd_monom_zero (s : ι → ℕ) (α : ι) (hs : s α = 0) (y : ι → ℝ) :
    pd α (pd α (monom s)) y = 0 := by
  have hEq : pd α (monom s) = fun _ => 0 := funext fun z => pd_monom_zero s α hs z
  rw [hEq, pd_const]

private lemma pd_pd_monom_one (s : ι → ℕ) (α : ι) (hs : s α = 1) (y : ι → ℝ) :
    pd α (pd α (monom s)) y = 0 := by
  have hEq : pd α (monom s) = fun z => (1 : ℝ) * monom (Function.update s α 0) z :=
    funext fun z => by simpa using pd_monom_succ s α 0 hs z
  rw [hEq, pd_const_mul ((tame_monom _).contDiff 1), pd_monom_zero _ α (by simp)]
  ring

private lemma pd_pd_monom_succ_succ (s : ι → ℕ) (α : ι) (k : ℕ) (hs : s α = k + 2) (y : ι → ℝ) :
    pd α (pd α (monom s)) y =
      ((k + 2 : ℝ) * (k + 1 : ℝ)) * monom (Function.update s α k) y := by
  have hEq : pd α (monom s) = fun z => (k + 2 : ℝ) * monom (Function.update s α (k + 1)) z :=
    funext fun z => by
      have := pd_monom_succ s α (k + 1) hs z
      push_cast at this ⊢
      linarith
  have hupd : Function.update (Function.update s α (k + 1)) α k = Function.update s α k := by
    ext β; by_cases h : β = α <;> simp [h]
  rw [hEq, pd_const_mul ((tame_monom _).contDiff 1),
    pd_monom_succ _ α k (by simp), hupd]
  ring

private lemma sum_update_lt (s : ι → ℕ) (α : ι) (k : ℕ) (hs : s α = k + 2) :
    ∑ β : ι, Function.update s α k β < ∑ β : ι, s β := by
  rw [← Finset.add_sum_erase Finset.univ (Function.update s α k) (Finset.mem_univ α),
    ← Finset.add_sum_erase Finset.univ s (Finset.mem_univ α)]
  have hsum : ∑ β ∈ Finset.univ.erase α, Function.update s α k β =
      ∑ β ∈ Finset.univ.erase α, s β :=
    Finset.sum_congr rfl fun β hβ => by
      have hne : β ≠ α := (Finset.mem_erase.mp hβ).1
      simp [hne]
  simp only [Function.update_self, hsum, hs]
  omega

/-- The Ornstein-Uhlenbeck number operator `N q = ∑ α (-∂²_α q + y_α ∂_α q)`. -/
private def opN (q : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ α : ι, (-pd α (pd α q) y + y α * pd α q y)

private lemma tame_opN {q : (ι → ℝ) → ℝ} (hq : Tame q) : Tame (opN q) := by
  have hEq : opN q = fun y => ∑ α : ι, (y α * pd α q y - pd α (pd α q) y) := by
    ext y; unfold opN; exact Finset.sum_congr rfl fun α _ => by ring
  rw [hEq]
  exact Reg.sum Finset.univ fun α _ =>
    ((reg_coord (Finset.mem_univ α)).mul (hq.pd α)).sub ((hq.pd α).pd α)

private lemma opN_zero (y : ι → ℝ) : opN (fun _ : ι → ℝ => (0 : ℝ)) y = 0 := by
  unfold opN
  have h0 : ∀ α : ι, pd α (fun _ : ι → ℝ => (0 : ℝ)) = fun _ => 0 :=
    fun α => funext fun z => pd_const 0 α z
  simp [h0, pd_const]

private lemma opN_add {q₁ q₂ : (ι → ℝ) → ℝ} (hq₁ : Tame q₁) (hq₂ : Tame q₂) (y : ι → ℝ) :
    opN (fun z => q₁ z + q₂ z) y = opN q₁ y + opN q₂ y := by
  unfold opN
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 : pd α (fun z => q₁ z + q₂ z) = fun z => pd α q₁ z + pd α q₂ z :=
    funext fun z => pd_add (hq₁.contDiff 1) (hq₂.contDiff 1) α z
  rw [h1, pd_add ((hq₁.pd α).contDiff 1) ((hq₂.pd α).contDiff 1)]
  ring

private lemma opN_const_mul {q : (ι → ℝ) → ℝ} (hq : Tame q) (c : ℝ) (y : ι → ℝ) :
    opN (fun z => c * q z) y = c * opN q y := by
  unfold opN
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 : pd α (fun z => c * q z) = fun z => c * pd α q z :=
    funext fun z => pd_const_mul (hq.contDiff 1) c α z
  rw [h1, pd_const_mul ((hq.pd α).contDiff 1)]
  ring

private lemma opN_sum (S : Finset ι) (Q : ι → (ι → ℝ) → ℝ)
    (hQ : ∀ α ∈ S, Tame (Q α)) (y : ι → ℝ) :
    opN (fun z => ∑ α ∈ S, Q α z) y = ∑ α ∈ S, opN (Q α) y := by
  revert hQ
  refine Finset.induction_on S ?_ ?_
  · intro _
    simpa using opN_zero y
  · intro α S hα ih hQ
    have hEq : (fun z => ∑ β ∈ insert α S, Q β z) = fun z => Q α z + ∑ β ∈ S, Q β z := by
      ext z; exact Finset.sum_insert hα
    rw [hEq, opN_add (hQ α (Finset.mem_insert_self α S))
      (Reg.sum S fun β hβ => hQ β (Finset.mem_insert_of_mem hβ)),
      ih fun β hβ => hQ β (Finset.mem_insert_of_mem hβ), Finset.sum_insert hα]

private lemma exists_opN_add_eq_monom {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∀ s : ι → ℕ, ∑ α : ι, s α = n →
      ∃ q : (ι → ℝ) → ℝ, Tame q ∧ ∀ y, opN q y + r * q y = monom s y := by
  refine Nat.strong_induction_on n fun n ih => ?_
  intro s hs
  have hrem : ∀ α : ι, ∃ qα : (ι → ℝ) → ℝ, Tame qα ∧
      ∀ y, opN qα y + r * qα y = pd α (pd α (monom s)) y := by
    intro α
    cases hα : s α with
    | zero =>
      refine ⟨fun _ => 0, reg_const 0, fun y => ?_⟩
      rw [opN_zero, pd_pd_monom_zero s α hα]
      ring
    | succ m =>
      cases hm : m with
      | zero =>
        refine ⟨fun _ => 0, reg_const 0, fun y => ?_⟩
        rw [opN_zero, pd_pd_monom_one s α (by omega)]
        ring
      | succ k =>
        have hsα : s α = k + 2 := by omega
        have hdeg : ∑ β : ι, Function.update s α k β < n := by
          have := sum_update_lt s α k hsα
          omega
        obtain ⟨q', hq'T, hq'eq⟩ := ih _ hdeg (Function.update s α k) rfl
        refine ⟨fun y => ((k + 2 : ℝ) * (k + 1 : ℝ)) * q' y, hq'T.const_mul _, fun y => ?_⟩
        dsimp only
        rw [opN_const_mul hq'T, pd_pd_monom_succ_succ s α k hsα, ← hq'eq y]
        ring
  choose qα hqαT hqαeq using hrem
  have hden : (n : ℝ) + r ≠ 0 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine ⟨fun y => ((n : ℝ) + r)⁻¹ * (monom s y + ∑ α : ι, qα α y), ?_, fun y => ?_⟩
  · exact ((tame_monom s).add (Reg.sum Finset.univ fun α _ => hqαT α)).const_mul _
  · rw [opN_const_mul ((tame_monom s).add (Reg.sum Finset.univ fun α _ => hqαT α)),
      opN_add (tame_monom s) (Reg.sum Finset.univ fun α _ => hqαT α),
      opN_sum Finset.univ qα (fun α _ => hqαT α)]
    have hmon : opN (monom s) y =
        (n : ℝ) * monom s y - ∑ α : ι, pd α (pd α (monom s)) y := by
      unfold opN
      simp_rw [mul_pd_monom]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Nat.cast_sum, hs]
      ring
    have hsum : ∑ α : ι, opN (qα α) y + r * ∑ α : ι, qα α y =
        ∑ α : ι, pd α (pd α (monom s)) y := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => hqαeq α y
    calc
      ((n : ℝ) + r)⁻¹ * (opN (monom s) y + ∑ α : ι, opN (qα α) y) +
          r * (((n : ℝ) + r)⁻¹ * (monom s y + ∑ α : ι, qα α y))
        = ((n : ℝ) + r)⁻¹ * ((opN (monom s) y + r * monom s y) +
            (∑ α : ι, opN (qα α) y + r * ∑ α : ι, qα α y)) := by ring
      _ = ((n : ℝ) + r)⁻¹ * (((n : ℝ) + r) * monom s y) := by rw [hmon, hsum]; ring
      _ = monom s y := by rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]

private lemma exists_opN_add_eq_eval {r : ℝ} (hr : 0 < r) (p : MvPolynomial ι ℝ) :
    ∃ q : (ι → ℝ) → ℝ, Tame q ∧ ∀ y, opN q y + r * q y = MvPolynomial.eval y p := by
  refine MvPolynomial.induction_on' p ?_ ?_
  · intro u a
    obtain ⟨q, hqT, hqeq⟩ := exists_opN_add_eq_monom hr (∑ α : ι, u α) (fun α => u α) rfl
    refine ⟨fun y => a * q y, hqT.const_mul a, fun y => ?_⟩
    dsimp only
    rw [opN_const_mul hqT, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype u (fun α k => y α ^ k) (fun α => pow_zero (y α))]
    have hq : opN q y + r * q y = ∏ β : ι, y β ^ u β := hqeq y
    rw [← hq]
    ring
  · intro p₁ p₂ ⟨q₁, hq₁T, hq₁eq⟩ ⟨q₂, hq₂T, hq₂eq⟩
    refine ⟨fun y => q₁ y + q₂ y, hq₁T.add hq₂T, fun y => ?_⟩
    dsimp only
    rw [opN_add hq₁T hq₂T, map_add, ← hq₁eq y, ← hq₂eq y]
    ring

private lemma integral_mul_opN {q : (ι → ℝ) → ℝ} (hq : Tame q) :
    ∫ y, q y * opN q y ∂stdG ι = ∑ α : ι, ∫ y, pd α q y ^ 2 ∂stdG ι := by
  have hα : ∀ α : ι, ∫ y, q y * (-pd α (pd α q) y + y α * pd α q y) ∂stdG ι =
      ∫ y, pd α q y ^ 2 ∂stdG ι := by
    intro α
    have hibp := Tame.ibp (hq.mul (hq.pd α)) α
    have h1 : ∀ y, pd α (fun y => q y * pd α q y) y =
        pd α q y ^ 2 + q y * pd α (pd α q) y := fun y => by
      rw [pd_mul (hq.contDiff 1) ((hq.pd α).contDiff 1)]; ring
    have h2 : ∀ y, q y * (-pd α (pd α q) y + y α * pd α q y) =
        y α * (q y * pd α q y) - q y * pd α (pd α q) y := fun y => by ring
    simp_rw [h1] at hibp
    simp_rw [h2]
    have hint1 : Integrable (fun y => pd α q y ^ 2) (stdG ι) :=
      Tame.integrable (tame_sq (hq.pd α))
    have hint2 : Integrable (fun y => q y * pd α (pd α q) y) (stdG ι) :=
      Tame.integrable (hq.mul ((hq.pd α).pd α))
    have hint3 : Integrable (fun y => y α * (q y * pd α q y)) (stdG ι) :=
      Tame.integrable ((reg_coord (Finset.mem_univ α)).mul (hq.mul (hq.pd α)))
    rw [integral_add hint1 hint2] at hibp
    rw [integral_sub hint3 hint2]
    linarith
  have hsum : ∀ y, q y * opN q y = ∑ α : ι, q y * (-pd α (pd α q) y + y α * pd α q y) := by
    intro y; unfold opN; rw [Finset.mul_sum]
  simp_rw [hsum]
  rw [integral_finset_sum Finset.univ]
  · exact Finset.sum_congr rfl fun α _ => hα α
  · intro α _
    have hEq : (fun y => q y * (-pd α (pd α q) y + y α * pd α q y)) =
        fun y => y α * (q y * pd α q y) - q y * pd α (pd α q) y := by ext y; ring
    rw [hEq]
    exact Tame.integrable (((reg_coord (Finset.mem_univ α)).mul (hq.mul (hq.pd α))).sub
      (hq.mul ((hq.pd α).pd α)))

private lemma opN_energy_bounds {r : ℝ} (hr : 0 < r) {q : (ι → ℝ) → ℝ} (hq : Tame q) :
    ∫ y, q y ^ 2 ∂stdG ι ≤ r⁻¹ ^ 2 * ∫ y, (opN q y + r * q y) ^ 2 ∂stdG ι ∧
    ∑ α : ι, ∫ y, pd α q y ^ 2 ∂stdG ι ≤ (2 * r)⁻¹ * ∫ y, (opN q y + r * q y) ^ 2 ∂stdG ι := by
  let h : (ι → ℝ) → ℝ := fun y => opN q y + r * q y
  have hhT : Tame h := (tame_opN hq).add (hq.const_mul r)
  have heq : ∫ y, q y * h y ∂stdG ι =
      ∑ α : ι, ∫ y, pd α q y ^ 2 ∂stdG ι + r * ∫ y, q y ^ 2 ∂stdG ι := by
    have h1 : ∀ y, q y * h y = q y * opN q y + r * q y ^ 2 := fun y => by
      dsimp only [h]; ring
    simp_rw [h1]
    rw [integral_add (Tame.integrable (hq.mul (tame_opN hq)))
        (Tame.integrable ((tame_sq hq).const_mul r)),
      integral_const_mul, integral_mul_opN hq]
  have hpw : ∀ y, q y * h y ≤ (r / 2) * q y ^ 2 + (2 * r)⁻¹ * h y ^ 2 := fun y => by
    have h2r : (0 : ℝ) < 2 * r := by linarith
    refine le_of_mul_le_mul_left ?_ h2r
    have hrhs : 2 * r * ((r / 2) * q y ^ 2 + (2 * r)⁻¹ * h y ^ 2) = r ^ 2 * q y ^ 2 + h y ^ 2 := by
      field_simp [ne_of_gt hr]
    rw [hrhs]
    nlinarith [sq_nonneg (r * q y - h y)]
  have hle : ∑ α : ι, ∫ y, pd α q y ^ 2 ∂stdG ι + r * ∫ y, q y ^ 2 ∂stdG ι ≤
      (r / 2) * ∫ y, q y ^ 2 ∂stdG ι + (2 * r)⁻¹ * ∫ y, h y ^ 2 ∂stdG ι := by
    rw [← heq]
    calc
      ∫ y, q y * h y ∂stdG ι
        ≤ ∫ y, ((r / 2) * q y ^ 2 + (2 * r)⁻¹ * h y ^ 2) ∂stdG ι :=
          integral_mono (Tame.integrable (hq.mul hhT))
            (Tame.integrable
              (((tame_sq hq).const_mul (r / 2)).add ((tame_sq hhT).const_mul (2 * r)⁻¹))) hpw
      _ = (r / 2) * ∫ y, q y ^ 2 ∂stdG ι + (2 * r)⁻¹ * ∫ y, h y ^ 2 ∂stdG ι := by
          rw [integral_add (Tame.integrable ((tame_sq hq).const_mul (r / 2)))
            (Tame.integrable ((tame_sq hhT).const_mul (2 * r)⁻¹)),
            integral_const_mul, integral_const_mul]
  have hQ0 : 0 ≤ ∫ y, q y ^ 2 ∂stdG ι := integral_nonneg fun _ => sq_nonneg _
  have hD0 : 0 ≤ ∑ α : ι, ∫ y, pd α q y ^ 2 ∂stdG ι :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hstep : ∑ α : ι, ∫ y, pd α q y ^ 2 ∂stdG ι + (r / 2) * ∫ y, q y ^ 2 ∂stdG ι ≤
      (2 * r)⁻¹ * ∫ y, h y ^ 2 ∂stdG ι := by linarith
  refine ⟨?_, ?_⟩
  · have hQ1 : (r / 2) * ∫ y, q y ^ 2 ∂stdG ι ≤ (2 * r)⁻¹ * ∫ y, h y ^ 2 ∂stdG ι := by linarith
    have hfac : (0 : ℝ) < 2 * r⁻¹ := by positivity
    have hQ2 := mul_le_mul_of_nonneg_left hQ1 (le_of_lt hfac)
    have hl : 2 * r⁻¹ * ((r / 2) * ∫ y, q y ^ 2 ∂stdG ι) = ∫ y, q y ^ 2 ∂stdG ι := by
      field_simp [ne_of_gt hr]
    have hr' : 2 * r⁻¹ * ((2 * r)⁻¹ * ∫ y, h y ^ 2 ∂stdG ι) = r⁻¹ ^ 2 * ∫ y, h y ^ 2 ∂stdG ι := by
      field_simp [ne_of_gt hr]
    rwa [hl, hr'] at hQ2
  · have : 0 ≤ (r / 2) * ∫ y, q y ^ 2 ∂stdG ι := mul_nonneg (by linarith) hQ0
    linarith

private lemma integral_coord_sq_mul_sq {q : (ι → ℝ) → ℝ} (hq : Tame q) (α : ι) :
    ∫ y, y α ^ 2 * q y ^ 2 ∂stdG ι ≤
      2 * ∫ y, q y ^ 2 ∂stdG ι + 4 * ∫ y, pd α q y ^ 2 ∂stdG ι := by
  have hibp := Tame.ibp ((reg_coord (Finset.mem_univ α)).mul (hq.mul hq)) α
  have h1 : ∀ y, pd α (fun y => y α * (q y * q y)) y =
      q y ^ 2 + 2 * (y α * q y) * pd α q y := fun y => by
    rw [pd_mul ((reg_coord (Finset.mem_univ α)).contDiff 1) ((hq.mul hq).contDiff 1),
      pd_coord, pd_mul (hq.contDiff 1) (hq.contDiff 1), if_pos rfl]
    ring
  have h2 : ∀ y, y α * (y α * (q y * q y)) = y α ^ 2 * q y ^ 2 := fun y => by ring
  simp_rw [h1, h2] at hibp
  have hpw : ∀ y, q y ^ 2 + 2 * (y α * q y) * pd α q y ≤
      q y ^ 2 + (1 / 2 : ℝ) * (y α ^ 2 * q y ^ 2) + 2 * pd α q y ^ 2 := fun y => by
    nlinarith [sq_nonneg (y α * q y - 2 * pd α q y)]
  have hi_q2 : Integrable (fun y => q y ^ 2) (stdG ι) := Tame.integrable (tame_sq hq)
  have hi_yq2 : Integrable (fun y => y α ^ 2 * q y ^ 2) (stdG ι) :=
    Tame.integrable ((tame_sq (reg_coord (Finset.mem_univ α))).mul (tame_sq hq))
  have hi_dq2 : Integrable (fun y => pd α q y ^ 2) (stdG ι) := Tame.integrable (tame_sq (hq.pd α))
  have hi_lhs : Integrable (fun y => q y ^ 2 + 2 * (y α * q y) * pd α q y) (stdG ι) :=
    Tame.integrable
      ((tame_sq hq).add ((((reg_coord (Finset.mem_univ α)).mul hq).const_mul 2).mul (hq.pd α)))
  have hi_mid : Integrable (fun y => q y ^ 2 + (1 / 2 : ℝ) * (y α ^ 2 * q y ^ 2)) (stdG ι) :=
    hi_q2.add (hi_yq2.const_mul (1 / 2 : ℝ))
  have hi_rhs : Integrable (fun y => q y ^ 2 + (1 / 2 : ℝ) * (y α ^ 2 * q y ^ 2) +
      2 * pd α q y ^ 2) (stdG ι) :=
    hi_mid.add (hi_dq2.const_mul (2 : ℝ))
  have hle : ∫ y, y α ^ 2 * q y ^ 2 ∂stdG ι ≤
      ∫ y, q y ^ 2 ∂stdG ι + (1 / 2 : ℝ) * ∫ y, y α ^ 2 * q y ^ 2 ∂stdG ι +
        2 * ∫ y, pd α q y ^ 2 ∂stdG ι := by
    calc
      ∫ y, y α ^ 2 * q y ^ 2 ∂stdG ι
        = ∫ y, (q y ^ 2 + 2 * (y α * q y) * pd α q y) ∂stdG ι := hibp.symm
      _ ≤ ∫ y, (q y ^ 2 + (1 / 2 : ℝ) * (y α ^ 2 * q y ^ 2) + 2 * pd α q y ^ 2) ∂stdG ι :=
          integral_mono hi_lhs hi_rhs hpw
      _ = ∫ y, q y ^ 2 ∂stdG ι + (1 / 2 : ℝ) * ∫ y, y α ^ 2 * q y ^ 2 ∂stdG ι +
            2 * ∫ y, pd α q y ^ 2 ∂stdG ι := by
          rw [integral_add hi_mid (hi_dq2.const_mul (2 : ℝ)),
            integral_add hi_q2 (hi_yq2.const_mul (1 / 2 : ℝ)),
            integral_const_mul, integral_const_mul]
  linarith

private lemma sq_sum_le_card_mul_sum_sq' {κ : Type*} (s : Finset κ) (f : κ → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
    intro i _
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl h1] at h
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at h
  have h2 : ∑ i ∈ s, 2 * f i = 2 * ∑ i ∈ s, f i := (Finset.mul_sum s f 2).symm
  rw [h2] at h
  nlinarith

private lemma exists_poly_sq_lt {u : (ι → ℝ) → ℝ} (hu : Tame u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : MvPolynomial ι ℝ, ∫ y, (u y - MvPolynomial.eval y p) ^ 2 ∂stdG ι < δ := by
  have hu_mem : MemLp u 2 (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    hu.memLp 2 (by simp)
  have hε : (0 : ENNReal) < ENNReal.ofReal (Real.sqrt δ) :=
    ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hδ)
  obtain ⟨p, hp⟩ := ProbabilityTheory.exists_eLpNorm_sub_eval_lt_pi_gaussianReal hu_mem hε
  refine ⟨p, ?_⟩
  let g : (ι → ℝ) → ℝ := u - fun z => MvPolynomial.eval z p
  have hgT : Tame g := hu.sub (tame_eval p)
  have hg_mem : MemLp g 2 (stdG ι) := hgT.memLp 2 (by simp)
  have hnorm : ‖hg_mem.toLp g‖ = (eLpNorm g 2 (stdG ι)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hg_mem.coeFn_toLp]
  have hsq : ∫ y, (u y - MvPolynomial.eval y p) ^ 2 ∂stdG ι = ‖hg_mem.toLp g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp] with y hy
    rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rfl
  have hlt : (eLpNorm g 2 (stdG ι)).toReal < Real.sqrt δ := by
    by_contra hle
    push_neg at hle
    have hne : eLpNorm g 2 (stdG ι) ≠ ⊤ := ne_top_of_lt hp
    have h1 : ENNReal.ofReal (Real.sqrt δ) ≤ eLpNorm g 2 (stdG ι) := by
      calc
        ENNReal.ofReal (Real.sqrt δ)
          ≤ ENNReal.ofReal (eLpNorm g 2 (stdG ι)).toReal := ENNReal.ofReal_le_ofReal hle
        _ = eLpNorm g 2 (stdG ι) := ENNReal.ofReal_toReal hne
    exact not_lt_of_ge h1 hp
  rw [hsq, hnorm]
  have hnonneg : 0 ≤ (eLpNorm g 2 (stdG ι)).toReal := ENNReal.toReal_nonneg
  nlinarith [Real.sq_sqrt (le_of_lt hδ), Real.sqrt_nonneg δ]

end Helpers

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)

private def potV (s : σ) (y : ι → ℝ) : ℝ :=
  ∑ α : ι, ((1 / 2 : ℝ) * pd α (pd α (X.J s)) y +
    (1 / 4 : ℝ) * pd α (X.J s) y ^ 2 - (1 / 2 : ℝ) * y α * pd α (X.J s) y)

private lemma tame_potV (s : σ) : Tame (potV X s) := by
  refine Reg.sum Finset.univ fun α _ => ?_
  have h1 : Tame (pd α (X.J s)) := ((X.mild_J s).2 α).mono (Finset.empty_subset _)
  have h2 : Tame (pd α (pd α (X.J s))) := h1.pd α
  have h3 : Tame (fun y => (1 / 2 : ℝ) * y α * pd α (X.J s) y) :=
    ((reg_coord (Finset.mem_univ α)).const_mul (1 / 2 : ℝ)).mul h1
  exact ((h2.const_mul (1 / 2 : ℝ)).add ((tame_sq h1).const_mul (1 / 4 : ℝ))).sub h3

private lemma exp_half_J_mul_shifted (s : σ) (r : ℝ) {q : (ι → ℝ) → ℝ} (hq : Tame q) (y : ι → ℝ) :
    let g : (ι → ℝ) → ℝ := fun z => Real.exp (-(1 / 2 : ℝ) * X.J s z) * q z
    Real.exp ((1 / 2 : ℝ) * X.J s y) *
      (∑ α : ι, (-pd α (pd α g) y + y α * pd α g y - pd α (X.J s) y * pd α g y) + r * g y) =
      opN q y + r * q y + potV X s y * q y := by
  intro g
  have hJ : Mild ∅ (X.J s) := X.mild_J s
  have hJ1 : ContDiff ℝ 1 (X.J s) := hJ.1
  let E_neg : (ι → ℝ) → ℝ := fun z => Real.exp (-(1 / 2 : ℝ) * X.J s z)
  have hE_tame : Tame E_neg := (hJ.const_mul (-(1 / 2 : ℝ))).exp_tame
  have hE_cd : ContDiff ℝ 1 E_neg := hE_tame.contDiff 1
  have hpdE : ∀ α : ι, ∀ z : ι → ℝ, pd α E_neg z = E_neg z * (-(1 / 2 : ℝ) * pd α (X.J s) z) := by
    intro α z
    rw [pd_exp (contDiff_const.mul hJ1), pd_const_mul hJ1]
  have hterm : ∀ α : ι,
      -pd α (pd α g) y + y α * pd α g y - pd α (X.J s) y * pd α g y =
        E_neg y * ((-pd α (pd α q) y + y α * pd α q y) +
          ((1 / 2 : ℝ) * pd α (pd α (X.J s)) y + (1 / 4 : ℝ) * pd α (X.J s) y ^ 2 -
            (1 / 2 : ℝ) * y α * pd α (X.J s) y) * q y) := by
    intro α
    let A : (ι → ℝ) → ℝ := fun z => pd α q z - (1 / 2 : ℝ) * pd α (X.J s) z * q z
    have hpdg : pd α g = fun z => E_neg z * A z := by
      ext z
      change pd α (fun w => E_neg w * q w) z = E_neg z * A z
      rw [pd_mul hE_cd (hq.contDiff 1), hpdE]
      dsimp only [A]
      ring
    have hJα_cd : ContDiff ℝ 1 (pd α (X.J s)) := (hJ.2 α).contDiff 1
    have hA_cd : ContDiff ℝ 1 A :=
      ((hq.pd α).contDiff 1).sub ((contDiff_const.mul hJα_cd).mul (hq.contDiff 1))
    have hpdA : pd α A y = pd α (pd α q) y -
        ((1 / 2 : ℝ) * pd α (pd α (X.J s)) y * q y + (1 / 2 : ℝ) * pd α (X.J s) y * pd α q y) := by
      dsimp only [A]
      rw [pd_sub ((hq.pd α).contDiff 1) ((contDiff_const.mul hJα_cd).mul (hq.contDiff 1)),
        pd_mul (contDiff_const.mul hJα_cd) (hq.contDiff 1), pd_const_mul hJα_cd]
    have hpd2g : pd α (pd α g) y =
        E_neg y * (-(1 / 2 : ℝ) * pd α (X.J s) y * A y + pd α A y) := by
      rw [hpdg, pd_mul hE_cd hA_cd, hpdE]
      ring
    have hpdg_y : pd α g y = E_neg y * A y := congrFun hpdg y
    rw [hpd2g, hpdg_y, hpdA]
    dsimp only [A]
    ring
  have hsum : ∑ α : ι, (-pd α (pd α g) y + y α * pd α g y - pd α (X.J s) y * pd α g y) =
      E_neg y * (opN q y + potV X s y * q y) := by
    rw [Finset.sum_congr rfl fun α _ => hterm α, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rfl
  have hexp_cancel : Real.exp ((1 / 2 : ℝ) * X.J s y) * E_neg y = 1 := by
    dsimp only [E_neg]
    rw [← Real.exp_add]
    have h0 : (1 / 2 : ℝ) * X.J s y + -(1 / 2 : ℝ) * X.J s y = 0 := by ring
    rw [h0, Real.exp_zero]
  rw [hsum]
  change Real.exp ((1 / 2 : ℝ) * X.J s y) * (E_neg y * (opN q y + potV X s y * q y) +
      r * (E_neg y * q y)) = opN q y + r * q y + potV X s y * q y
  calc
    Real.exp ((1 / 2 : ℝ) * X.J s y) *
        (E_neg y * (opN q y + potV X s y * q y) + r * (E_neg y * q y))
      = (Real.exp ((1 / 2 : ℝ) * X.J s y) * E_neg y) *
          (opN q y + r * q y + potV X s y * q y) := by ring
    _ = opN q y + r * q y + potV X s y * q y := by rw [hexp_cancel, one_mul]

private lemma exists_potV_sq_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : σ, ∀ y : ι → ℝ,
      potV X s y ^ 2 ≤ K * (1 + ∑ α : ι, y α ^ 2) := by
  have hb1 : ∀ s : σ, ∀ α : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |pd α (X.J s) y| ≤ C := by
    intro s α
    obtain ⟨C, hC⟩ := ((X.mild_J s).2 α).grow
    simp only [Finset.sum_empty, mul_zero, Real.exp_zero, mul_one] at hC
    exact ⟨max 0 C, le_max_left _ _, fun y => le_trans (hC y) (le_max_right _ _)⟩
  have hb2 : ∀ s : σ, ∀ α : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |pd α (pd α (X.J s)) y| ≤ C := by
    intro s α
    obtain ⟨C, hC⟩ := (((X.mild_J s).2 α).pd α).grow
    simp only [Finset.sum_empty, mul_zero, Real.exp_zero, mul_one] at hC
    exact ⟨max 0 C, le_max_left _ _, fun y => le_trans (hC y) (le_max_right _ _)⟩
  choose c₁ hc₁0 hc₁ using hb1
  choose c₂ hc₂0 hc₂ using hb2
  let M₁ : ℝ := ∑ s : σ, ∑ α : ι, c₁ s α
  let M₂ : ℝ := ∑ s : σ, ∑ α : ι, c₂ s α
  have hM₁0 : 0 ≤ M₁ :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun α _ => hc₁0 s α
  have hM₂0 : 0 ≤ M₂ :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun α _ => hc₂0 s α
  have hM₁ : ∀ s : σ, ∀ α : ι, ∀ y, |pd α (X.J s) y| ≤ M₁ := fun s α y =>
    le_trans (hc₁ s α y)
      (le_trans (Finset.single_le_sum (fun β _ => hc₁0 s β) (Finset.mem_univ α))
        (Finset.single_le_sum (fun t _ => Finset.sum_nonneg fun β _ => hc₁0 t β)
          (Finset.mem_univ s)))
  have hM₂ : ∀ s : σ, ∀ α : ι, ∀ y, |pd α (pd α (X.J s)) y| ≤ M₂ := fun s α y =>
    le_trans (hc₂ s α y)
      (le_trans (Finset.single_le_sum (fun β _ => hc₂0 s β) (Finset.mem_univ α))
        (Finset.single_le_sum (fun t _ => Finset.sum_nonneg fun β _ => hc₂0 t β)
          (Finset.mem_univ s)))
  let A : ℝ := (1 / 2 : ℝ) * M₂ + (1 / 4 : ℝ) * M₁ ^ 2
  have hA0 : 0 ≤ A := by positivity
  let K : ℝ := (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (2 * A ^ 2) + (1 / 2 : ℝ) * M₁ ^ 2)
  refine ⟨K, by positivity, fun s y => ?_⟩
  have hterm : ∀ α : ι,
      ((1 / 2 : ℝ) * pd α (pd α (X.J s)) y + (1 / 4 : ℝ) * pd α (X.J s) y ^ 2 -
        (1 / 2 : ℝ) * y α * pd α (X.J s) y) ^ 2 ≤
        2 * A ^ 2 + (1 / 2 : ℝ) * M₁ ^ 2 * y α ^ 2 := by
    intro α
    let t₁ : ℝ := (1 / 2 : ℝ) * pd α (pd α (X.J s)) y + (1 / 4 : ℝ) * pd α (X.J s) y ^ 2
    let t₂ : ℝ := (1 / 2 : ℝ) * y α * pd α (X.J s) y
    have hp1_sq : pd α (X.J s) y ^ 2 ≤ M₁ ^ 2 := by
      have := abs_le.mp (hM₁ s α y)
      nlinarith
    have ht1_abs : |t₁| ≤ A := by
      have h1 : |pd α (pd α (X.J s)) y| ≤ M₂ := hM₂ s α y
      have h2 : |pd α (X.J s) y ^ 2| ≤ M₁ ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact hp1_sq
      calc
        |t₁| ≤ |(1 / 2 : ℝ) * pd α (pd α (X.J s)) y| + |(1 / 4 : ℝ) * pd α (X.J s) y ^ 2| :=
            abs_add_le _ _
        _ = (1 / 2 : ℝ) * |pd α (pd α (X.J s)) y| + (1 / 4 : ℝ) * |pd α (X.J s) y ^ 2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        _ ≤ A := by dsimp only [A]; linarith
    have ht1_sq : t₁ ^ 2 ≤ A ^ 2 := by
      have := abs_le.mp ht1_abs
      nlinarith
    have ht2_sq : t₂ ^ 2 ≤ (1 / 4 : ℝ) * M₁ ^ 2 * y α ^ 2 := by
      have : t₂ ^ 2 = (1 / 4 : ℝ) * y α ^ 2 * pd α (X.J s) y ^ 2 := by dsimp only [t₂]; ring
      rw [this]
      have hy0 : 0 ≤ (1 / 4 : ℝ) * y α ^ 2 := by positivity
      nlinarith
    change (t₁ - t₂) ^ 2 ≤ 2 * A ^ 2 + (1 / 2 : ℝ) * M₁ ^ 2 * y α ^ 2
    nlinarith [sq_nonneg (t₁ + t₂)]
  have hsum_nonneg : 0 ≤ ∑ α : ι, y α ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcard0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc
    potV X s y ^ 2
      ≤ (Fintype.card ι : ℝ) * ∑ α : ι,
          ((1 / 2 : ℝ) * pd α (pd α (X.J s)) y + (1 / 4 : ℝ) * pd α (X.J s) y ^ 2 -
            (1 / 2 : ℝ) * y α * pd α (X.J s) y) ^ 2 := by
        unfold potV
        simpa only [Finset.card_univ] using sq_sum_le_card_mul_sum_sq' Finset.univ
          (fun α => (1 / 2 : ℝ) * pd α (pd α (X.J s)) y + (1 / 4 : ℝ) * pd α (X.J s) y ^ 2 -
            (1 / 2 : ℝ) * y α * pd α (X.J s) y)
    _ ≤ (Fintype.card ι : ℝ) * ∑ α : ι, (2 * A ^ 2 + (1 / 2 : ℝ) * M₁ ^ 2 * y α ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hterm α) hcard0
    _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (2 * A ^ 2)) +
          (Fintype.card ι : ℝ) * ((1 / 2 : ℝ) * M₁ ^ 2) * ∑ α : ι, y α ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
    _ ≤ K * (1 + ∑ α : ι, y α ^ 2) := by
        dsimp only [K]
        have h1 : 0 ≤ (Fintype.card ι : ℝ) * ((1 / 2 : ℝ) * M₁ ^ 2) := by positivity
        have h2 : 0 ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (2 * A ^ 2)) *
            ∑ α : ι, y α ^ 2 := by positivity
        nlinarith

private lemma potV_sq_contraction {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ s : σ, ∀ y : ι → ℝ, potV X s y ^ 2 ≤ K * (1 + ∑ α : ι, y α ^ 2))
    {r : ℝ} (hr : max 1 (16 * K * (3 + 2 * (Fintype.card ι : ℝ)) + 1) ≤ r)
    (s : σ) {q : (ι → ℝ) → ℝ} (hq : Tame q) :
    ∫ y, (potV X s y * q y) ^ 2 ∂stdG ι ≤
      (1 / 16 : ℝ) * ∫ y, (opN q y + r * q y) ^ 2 ∂stdG ι := by
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hr2 : 16 * K * (3 + 2 * (Fintype.card ι : ℝ)) ≤ r := by
    have := le_trans (le_max_right (1 : ℝ) (16 * K * (3 + 2 * (Fintype.card ι : ℝ)) + 1)) hr
    linarith
  have hpw : ∀ y, (potV X s y * q y) ^ 2 ≤
      K * (q y ^ 2 + ∑ α : ι, y α ^ 2 * q y ^ 2) := fun y => by
    have h1 := hK s y
    have h2 : (potV X s y * q y) ^ 2 = potV X s y ^ 2 * q y ^ 2 := by ring
    rw [h2]
    calc
      potV X s y ^ 2 * q y ^ 2
        ≤ (K * (1 + ∑ α : ι, y α ^ 2)) * q y ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = K * (q y ^ 2 + ∑ α : ι, y α ^ 2 * q y ^ 2) := by
          rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
  have hi_lhs : Integrable (fun y => (potV X s y * q y) ^ 2) (stdG ι) :=
    Tame.integrable (tame_sq ((tame_potV X s).mul hq))
  have hi_q2 : Integrable (fun y => q y ^ 2) (stdG ι) := Tame.integrable (tame_sq hq)
  have hi_yq2 : ∀ α : ι, Integrable (fun y => y α ^ 2 * q y ^ 2) (stdG ι) := fun α =>
    Tame.integrable ((tame_sq (reg_coord (Finset.mem_univ α))).mul (tame_sq hq))
  have hi_sum : Integrable (fun y => ∑ α : ι, y α ^ 2 * q y ^ 2) (stdG ι) :=
    Tame.integrable (Reg.sum Finset.univ fun α _ =>
      (tame_sq (reg_coord (Finset.mem_univ α))).mul (tame_sq hq))
  have hint : ∫ y, (potV X s y * q y) ^ 2 ∂stdG ι ≤
      K * (∫ y, q y ^ 2 ∂stdG ι + ∑ α : ι, ∫ y, y α ^ 2 * q y ^ 2 ∂stdG ι) := by
    calc
      ∫ y, (potV X s y * q y) ^ 2 ∂stdG ι
        ≤ ∫ y, K * (q y ^ 2 + ∑ α : ι, y α ^ 2 * q y ^ 2) ∂stdG ι :=
          integral_mono hi_lhs ((hi_q2.add hi_sum).const_mul K) hpw
      _ = K * (∫ y, q y ^ 2 ∂stdG ι + ∑ α : ι, ∫ y, y α ^ 2 * q y ^ 2 ∂stdG ι) := by
          rw [integral_const_mul, integral_add hi_q2 hi_sum,
            integral_finset_sum Finset.univ fun α _ => hi_yq2 α]
  have hyq : ∑ α : ι, ∫ y, y α ^ 2 * q y ^ 2 ∂stdG ι ≤
      2 * (Fintype.card ι : ℝ) * ∫ y, q y ^ 2 ∂stdG ι +
        4 * ∑ α : ι, ∫ y, pd α q y ^ 2 ∂stdG ι := by
    calc
      ∑ α : ι, ∫ y, y α ^ 2 * q y ^ 2 ∂stdG ι
        ≤ ∑ α : ι, (2 * ∫ y, q y ^ 2 ∂stdG ι + 4 * ∫ y, pd α q y ^ 2 ∂stdG ι) :=
          Finset.sum_le_sum fun α _ => integral_coord_sq_mul_sq hq α
      _ = 2 * (Fintype.card ι : ℝ) * ∫ y, q y ^ 2 ∂stdG ι +
            4 * ∑ α : ι, ∫ y, pd α q y ^ 2 ∂stdG ι := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
  obtain ⟨hQ, hD⟩ := opN_energy_bounds hr0 hq
  have hH0 : 0 ≤ ∫ y, (opN q y + r * q y) ^ 2 ∂stdG ι := integral_nonneg fun _ => sq_nonneg _
  have hinv_sq : r⁻¹ ^ 2 ≤ r⁻¹ := by
    have hinv0 : 0 ≤ r⁻¹ := inv_nonneg.mpr (le_of_lt hr0)
    have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr0)
    nlinarith
  have h4 : (4 : ℝ) * (2 * r)⁻¹ = 2 * r⁻¹ := by
    field_simp [ne_of_gt hr0]; ring
  have h4D : 4 * ∑ α : ι, ∫ y, pd α q y ^ 2 ∂stdG ι ≤
      2 * r⁻¹ * ∫ y, (opN q y + r * q y) ^ 2 ∂stdG ι := by
    rw [← h4, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (by norm_num)
  have hcomb : ∫ y, q y ^ 2 ∂stdG ι + ∑ α : ι, ∫ y, y α ^ 2 * q y ^ 2 ∂stdG ι ≤
      (3 + 2 * (Fintype.card ι : ℝ)) * r⁻¹ * ∫ y, (opN q y + r * q y) ^ 2 ∂stdG ι := by
    have hcard0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hQ' : ∫ y, q y ^ 2 ∂stdG ι ≤ r⁻¹ * ∫ y, (opN q y + r * q y) ^ 2 ∂stdG ι :=
      le_trans hQ (mul_le_mul_of_nonneg_right hinv_sq hH0)
    nlinarith
  have hK_le : K * ((3 + 2 * (Fintype.card ι : ℝ)) * r⁻¹) ≤ 1 / 16 := by
    have h16r : (0 : ℝ) < 16 * r := by linarith
    refine le_of_mul_le_mul_left ?_ h16r
    have hl : 16 * r * (K * ((3 + 2 * (Fintype.card ι : ℝ)) * r⁻¹)) =
        16 * K * (3 + 2 * (Fintype.card ι : ℝ)) := by
      field_simp [ne_of_gt hr0]
    rw [hl]
    linarith
  calc
    ∫ y, (potV X s y * q y) ^ 2 ∂stdG ι
      ≤ K * (∫ y, q y ^ 2 ∂stdG ι + ∑ α : ι, ∫ y, y α ^ 2 * q y ^ 2 ∂stdG ι) := hint
    _ ≤ K * ((3 + 2 * (Fintype.card ι : ℝ)) * r⁻¹ *
          ∫ y, (opN q y + r * q y) ^ 2 ∂stdG ι) :=
        mul_le_mul_of_nonneg_left hcomb hK0
    _ = K * ((3 + 2 * (Fintype.card ι : ℝ)) * r⁻¹) *
          ∫ y, (opN q y + r * q y) ^ 2 ∂stdG ι := by ring
    _ ≤ (1 / 16 : ℝ) * ∫ y, (opN q y + r * q y) ^ 2 ∂stdG ι :=
        mul_le_mul_of_nonneg_right hK_le hH0

private lemma exists_tame_approx_iter (s : σ) {r : ℝ} (hr : 0 < r)
    (hpot : ∀ q : (ι → ℝ) → ℝ, Tame q →
      ∫ y, (potV X s y * q y) ^ 2 ∂stdG ι ≤
        (1 / 16 : ℝ) * ∫ y, (opN q y + r * q y) ^ 2 ∂stdG ι)
    (n : ℕ) :
    ∀ u : (ι → ℝ) → ℝ, Tame u → ∀ δ > 0,
      ∃ q : (ι → ℝ) → ℝ, Tame q ∧
        ∫ y, (u y - (opN q y + r * q y + potV X s y * q y)) ^ 2 ∂stdG ι ≤
          (1 / 2 : ℝ) ^ n * ∫ y, u y ^ 2 ∂stdG ι + δ := by
  induction n with
  | zero =>
    intro u _ δ hδ
    refine ⟨fun _ => 0, reg_const 0, ?_⟩
    simp [opN_zero]
    linarith
  | succ n ih =>
    intro u hu δ hδ
    have hη : 0 < (2 / 9 : ℝ) * δ := by linarith
    obtain ⟨p, hp⟩ := exists_poly_sq_lt hu hη
    obtain ⟨q₁, hq₁T, hq₁eq⟩ := exists_opN_add_eq_eval hr p
    let u' : (ι → ℝ) → ℝ := fun y => u y - (opN q₁ y + r * q₁ y + potV X s y * q₁ y)
    have hu'T : Tame u' :=
      hu.sub (((tame_opN hq₁T).add (hq₁T.const_mul r)).add ((tame_potV X s).mul hq₁T))
    have hstep : ∫ y, u' y ^ 2 ∂stdG ι ≤ (1 / 2 : ℝ) * ∫ y, u y ^ 2 ∂stdG ι + δ / 2 := by
      have hpw1 : ∀ y, u' y ^ 2 ≤
          2 * (u y - MvPolynomial.eval y p) ^ 2 + 2 * (potV X s y * q₁ y) ^ 2 := fun y => by
        have h1 : u' y = (u y - MvPolynomial.eval y p) - potV X s y * q₁ y := by
          dsimp only [u']; rw [hq₁eq y]; ring
        rw [h1]
        nlinarith [sq_nonneg ((u y - MvPolynomial.eval y p) + potV X s y * q₁ y)]
      have hpw2 : ∀ y, (opN q₁ y + r * q₁ y) ^ 2 ≤
          2 * u y ^ 2 + 2 * (u y - MvPolynomial.eval y p) ^ 2 := fun y => by
        rw [hq₁eq y]
        nlinarith [sq_nonneg (u y + (u y - MvPolynomial.eval y p))]
      have hi_u' : Integrable (fun y => u' y ^ 2) (stdG ι) := Tame.integrable (tame_sq hu'T)
      have hi_diff : Integrable (fun y => (u y - MvPolynomial.eval y p) ^ 2) (stdG ι) :=
        Tame.integrable (tame_sq (hu.sub (tame_eval p)))
      have hi_Vq : Integrable (fun y => (potV X s y * q₁ y) ^ 2) (stdG ι) :=
        Tame.integrable (tame_sq ((tame_potV X s).mul hq₁T))
      have hi_h : Integrable (fun y => (opN q₁ y + r * q₁ y) ^ 2) (stdG ι) :=
        Tame.integrable (tame_sq ((tame_opN hq₁T).add (hq₁T.const_mul r)))
      have hi_u : Integrable (fun y => u y ^ 2) (stdG ι) := Tame.integrable (tame_sq hu)
      have hint1 : ∫ y, u' y ^ 2 ∂stdG ι ≤
          2 * ∫ y, (u y - MvPolynomial.eval y p) ^ 2 ∂stdG ι +
            2 * ∫ y, (potV X s y * q₁ y) ^ 2 ∂stdG ι := by
        calc
          ∫ y, u' y ^ 2 ∂stdG ι
            ≤ ∫ y, (2 * (u y - MvPolynomial.eval y p) ^ 2 +
                2 * (potV X s y * q₁ y) ^ 2) ∂stdG ι :=
              integral_mono hi_u' ((hi_diff.const_mul 2).add (hi_Vq.const_mul 2)) hpw1
          _ = 2 * ∫ y, (u y - MvPolynomial.eval y p) ^ 2 ∂stdG ι +
                2 * ∫ y, (potV X s y * q₁ y) ^ 2 ∂stdG ι := by
              rw [integral_add (hi_diff.const_mul 2) (hi_Vq.const_mul 2),
                integral_const_mul, integral_const_mul]
      have hint2 : ∫ y, (opN q₁ y + r * q₁ y) ^ 2 ∂stdG ι ≤
          2 * ∫ y, u y ^ 2 ∂stdG ι +
            2 * ∫ y, (u y - MvPolynomial.eval y p) ^ 2 ∂stdG ι := by
        calc
          ∫ y, (opN q₁ y + r * q₁ y) ^ 2 ∂stdG ι
            ≤ ∫ y, (2 * u y ^ 2 + 2 * (u y - MvPolynomial.eval y p) ^ 2) ∂stdG ι :=
              integral_mono hi_h ((hi_u.const_mul 2).add (hi_diff.const_mul 2)) hpw2
          _ = 2 * ∫ y, u y ^ 2 ∂stdG ι +
                2 * ∫ y, (u y - MvPolynomial.eval y p) ^ 2 ∂stdG ι := by
              rw [integral_add (hi_u.const_mul 2) (hi_diff.const_mul 2),
                integral_const_mul, integral_const_mul]
      have hVq := hpot q₁ hq₁T
      have hu0 : 0 ≤ ∫ y, u y ^ 2 ∂stdG ι := integral_nonneg fun _ => sq_nonneg _
      linarith
    obtain ⟨q₂, hq₂T, hq₂le⟩ := ih u' hu'T (δ / 2) (by linarith)
    refine ⟨fun y => q₁ y + q₂ y, hq₁T.add hq₂T, ?_⟩
    have hEq : ∀ y,
        (u y - (opN (fun z => q₁ z + q₂ z) y + r * (q₁ y + q₂ y) +
          potV X s y * (q₁ y + q₂ y))) ^ 2 =
        (u' y - (opN q₂ y + r * q₂ y + potV X s y * q₂ y)) ^ 2 := fun y => by
      rw [opN_add hq₁T hq₂T]; dsimp only [u']; ring
    simp_rw [hEq]
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    calc
      ∫ y, (u' y - (opN q₂ y + r * q₂ y + potV X s y * q₂ y)) ^ 2 ∂stdG ι
        ≤ (1 / 2 : ℝ) ^ n * ∫ y, u' y ^ 2 ∂stdG ι + δ / 2 := hq₂le
      _ ≤ (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) * ∫ y, u y ^ 2 ∂stdG ι + δ / 2) + δ / 2 := by
          nlinarith
      _ = (1 / 2 : ℝ) ^ (n + 1) * ∫ y, u y ^ 2 ∂stdG ι +
            (1 / 2 : ℝ) ^ n * (δ / 2) + δ / 2 := by
          rw [pow_succ]; ring
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) * ∫ y, u y ^ 2 ∂stdG ι + δ := by nlinarith

private lemma exists_tame_approx (s : σ) {r : ℝ} (hr : 0 < r)
    (hpot : ∀ q : (ι → ℝ) → ℝ, Tame q →
      ∫ y, (potV X s y * q y) ^ 2 ∂stdG ι ≤
        (1 / 16 : ℝ) * ∫ y, (opN q y + r * q y) ^ 2 ∂stdG ι)
    {u : (ι → ℝ) → ℝ} (hu : Tame u) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : (ι → ℝ) → ℝ, Tame q ∧
      ∫ y, (u y - (opN q y + r * q y + potV X s y * q y)) ^ 2 ∂stdG ι < ε := by
  let M : ℝ := max 1 (∫ y, u y ^ 2 ∂stdG ι)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hIu_le : ∫ y, u y ^ 2 ∂stdG ι ≤ M := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) hM_pos)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨q, hqT, hqle⟩ := exists_tame_approx_iter X s hr hpot n u hu (ε / 2) (half_pos hε)
  refine ⟨q, hqT, ?_⟩
  have hpow : (1 / 2 : ℝ) ^ n * ∫ y, u y ^ 2 ∂stdG ι < ε / 2 := by
    calc
      (1 / 2 : ℝ) ^ n * ∫ y, u y ^ 2 ∂stdG ι
        ≤ (1 / 2 : ℝ) ^ n * M := mul_le_mul_of_nonneg_left hIu_le (by positivity)
      _ < (ε / 2) / M * M := mul_lt_mul_of_pos_right hn hM_pos
      _ = ε / 2 := by have : M ≠ 0 := ne_of_gt hM_pos; field_simp
  linarith

/-- For large `r` the operator `D* D + r` has dense range. -/
theorem dense_shifted : ∃ r₀ : ℝ, ∀ r ≥ r₀, ∀ w : Fn ι σ, TameS w → ∀ ε > 0, ∃ f : Fn ι σ, TameS f ∧
    X.E (fun s y => (w s y - (X.Dstar (fun α s => pd α (f s)) s y + r * f s y)) ^ 2) < ε := by
  obtain ⟨K, hK0, hK⟩ := exists_potV_sq_bound X
  refine ⟨max 1 (16 * K * (3 + 2 * (Fintype.card ι : ℝ)) + 1), ?_⟩
  intro r hr w hw ε hε
  have hpot : ∀ s : σ, ∀ q : (ι → ℝ) → ℝ, Tame q →
      ∫ y, (potV X s y * q y) ^ 2 ∂stdG ι ≤
        (1 / 16 : ℝ) * ∫ y, (opN q y + r * q y) ^ 2 ∂stdG ι :=
    fun s q hq => potV_sq_contraction X hK0 hK hr s hq
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hr)
  have hε' : 0 < ε / ((Fintype.card σ : ℝ) + 1) := by
    have hden : (0 : ℝ) < (Fintype.card σ : ℝ) + 1 := by positivity
    exact div_pos hε hden
  have hper_s : ∀ s : σ, ∃ g : (ι → ℝ) → ℝ, Tame g ∧
      ∫ y, Real.exp (X.J s y) *
        (w s y - (∑ α : ι, (-pd α (pd α g) y + y α * pd α g y - pd α (X.J s) y * pd α g y) +
          r * g y)) ^ 2 ∂stdG ι < ε / ((Fintype.card σ : ℝ) + 1) := by
    intro s
    let u : (ι → ℝ) → ℝ := fun y => Real.exp ((1 / 2 : ℝ) * X.J s y) * w s y
    have huT : Tame u := ((X.mild_J s).const_mul (1 / 2 : ℝ)).exp_tame.mul (hw s)
    obtain ⟨q, hqT, hq_lt⟩ := exists_tame_approx X s hr0 (hpot s) huT hε'
    let g : (ι → ℝ) → ℝ := fun y => Real.exp (-(1 / 2 : ℝ) * X.J s y) * q y
    refine ⟨g, ((X.mild_J s).const_mul (-(1 / 2 : ℝ))).exp_tame.mul hqT, ?_⟩
    have hEq : ∀ y, Real.exp (X.J s y) *
        (w s y - (∑ α : ι, (-pd α (pd α g) y + y α * pd α g y - pd α (X.J s) y * pd α g y) +
          r * g y)) ^ 2 =
        (u y - (opN q y + r * q y + potV X s y * q y)) ^ 2 := fun y => by
      have hexp : Real.exp (X.J s y) = Real.exp ((1 / 2 : ℝ) * X.J s y) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hconj := exp_half_J_mul_shifted X s r hqT y
      calc
        Real.exp (X.J s y) *
            (w s y - (∑ α : ι, (-pd α (pd α g) y + y α * pd α g y - pd α (X.J s) y * pd α g y) +
              r * g y)) ^ 2
          = (Real.exp ((1 / 2 : ℝ) * X.J s y) * w s y -
              Real.exp ((1 / 2 : ℝ) * X.J s y) *
                (∑ α : ι, (-pd α (pd α g) y + y α * pd α g y - pd α (X.J s) y * pd α g y) +
                  r * g y)) ^ 2 := by rw [hexp]; ring
        _ = (u y - (opN q y + r * q y + potV X s y * q y)) ^ 2 := by rw [hconj]
    simp_rw [hEq]
    exact hq_lt
  choose f hfT hf_lt using hper_s
  refine ⟨f, hfT, ?_⟩
  unfold E Dstar p
  calc
    ∑ s : σ, ∫ y, Real.exp (X.J s y) *
        (w s y - (∑ α : ι, (-pd α (pd α (f s)) y + y α * pd α (f s) y -
          pd α (X.J s) y * pd α (f s) y) + r * f s y)) ^ 2 ∂stdG ι
      ≤ ∑ _s : σ, (ε / ((Fintype.card σ : ℝ) + 1)) :=
        Finset.sum_le_sum fun s _ => le_of_lt (hf_lt s)
    _ = (Fintype.card σ : ℝ) * (ε / ((Fintype.card σ : ℝ) + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ < ((Fintype.card σ : ℝ) + 1) * (ε / ((Fintype.card σ : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) hε'
    _ = ε := by
        have hne : (Fintype.card σ : ℝ) + 1 ≠ 0 := by positivity
        field_simp

end SpinGlass.Chain
