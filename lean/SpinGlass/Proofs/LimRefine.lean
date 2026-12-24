module

public import SpinGlass.Proofs.LimStep

/-! Two step paths have a common list of times. New times with zero increments change
neither the path nor the recursion. -/
@[expose] public section
noncomputable section

set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 0

open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {k : ℕ}

/-- `r` describes the same path as `l`, with the same recursion. -/
structure Grid.Refines (ν : FiniteLaw k) (l r : Grid k) : Prop where
  valid : r.Valid
  path : r.path = l.path
  last : Grid.last 0 r = Grid.last 0 l
  objective : ∀ h, ν.objective r h = ν.objective l h
  moment : ∀ h, ∀ s ∈ unitTime, ν.spinMoment r h s = ν.spinMoment l h s

namespace Grid

private def ins (t : ℝ) : Mat k → Grid k → Grid k
  | p, [] => [(t, p)]
  | p, (a, q) :: l =>
      if t < a then (t, p) :: (a, q) :: l
      else if t = a then (a, q) :: l
      else (a, q) :: ins t q l

private lemma ins_valueAt (t : ℝ) (p : Mat k) (l : Grid k) :
    Grid.valueAt p (ins t p l) = Grid.valueAt p l := by
  induction l generalizing p with
  | nil =>
      funext s
      simp [ins, Grid.valueAt]
  | cons aq l ih =>
      rcases aq with ⟨a, q⟩
      by_cases hta : t < a
      · funext s
        by_cases hst : s < t
        · have hsa : s < a := lt_trans hst hta
          simp [ins, hta, Grid.valueAt, hst, hsa]
        · simp [ins, hta, Grid.valueAt, hst]
      · by_cases hte : t = a
        · simp [ins, hta, hte]
        · funext s
          simp [ins, hta, hte, Grid.valueAt, ih q]

private lemma ins_last (t : ℝ) (p : Mat k) (l : Grid k) :
    Grid.last p (ins t p l) = Grid.last p l := by
  induction l generalizing p with
  | nil => rfl
  | cons aq l ih =>
      rcases aq with ⟨a, q⟩
      by_cases hta : t < a
      · simp [ins, hta, Grid.last]
      · by_cases hte : t = a
        · simp [ins, hta, hte]
        · simp [ins, hta, hte, Grid.last, ih]

private lemma ins_recursion (f : Vec k → ℝ) (t : ℝ) (p : Mat k) (l : Grid k) :
    Grid.recursion f p (ins t p l) = Grid.recursion f p l := by
  induction l generalizing p with
  | nil =>
      funext x
      simp [ins, Grid.recursion, logStep_zero]
  | cons aq l ih =>
      rcases aq with ⟨a, q⟩
      by_cases hta : t < a
      · funext x
        simp [ins, hta, Grid.recursion, logStep_zero]
      · by_cases hte : t = a
        · simp [ins, hta, hte]
        · funext x
          simp only [ins, if_neg hta, if_neg hte, Grid.recursion, ih]

private lemma ins_condMean (f : Vec k → ℝ) (m : Vec k → Vec k)
    (t : ℝ) (p : Mat k) (l : Grid k) :
    Grid.condMean f m p (ins t p l) = Grid.condMean f m p l := by
  induction l generalizing p with
  | nil =>
      funext x
      simp [ins, Grid.condMean, Grid.recursion, tiltStep_zero]
  | cons aq l ih =>
      rcases aq with ⟨a, q⟩
      by_cases hta : t < a
      · funext x
        simp [ins, hta, Grid.condMean, tiltStep_zero]
      · by_cases hte : t = a
        · simp [ins, hta, hte]
        · funext x
          simp only [ins, if_neg hta, if_neg hte, Grid.condMean,
            ins_recursion, ih]

private lemma ins_moment_zero (f : Vec k → ℝ) (m : Vec k → Vec k)
    (t : ℝ) (p : Mat k) (l : Grid k) :
    Grid.moment f m 0 p (ins t p l) = Grid.moment f m 0 p l := by
  funext x
  simp only [Grid.moment, ins_condMean]

private lemma ins_moment (f : Vec k → ℝ) (m : Vec k → Vec k)
    (t : ℝ) (p : Mat k) (l : Grid k) (s : ℝ) :
    Grid.moment f m (Grid.index (ins t p l) s) p (ins t p l) =
      Grid.moment f m (Grid.index l s) p l := by
  induction l generalizing p with
  | nil =>
      funext x
      by_cases hst : s < t
      · simp [ins, Grid.index, hst, Grid.moment, Grid.condMean,
          Grid.recursion, tiltStep_zero]
      · simp [ins, Grid.index, hst, Grid.moment, Grid.condMean,
          Grid.recursion, tiltStep_zero]
  | cons aq l ih =>
      rcases aq with ⟨a, q⟩
      by_cases hta : t < a
      · by_cases hst : s < t
        · have hsa : s < a := lt_trans hst hta
          have hi₁ : Grid.index (ins t p ((a, q) :: l)) s = 0 := by
            simp [ins, hta, Grid.index, hst]
          have hi₂ : Grid.index ((a, q) :: l) s = 0 := by
            simp [Grid.index, hsa]
          rw [hi₁, hi₂]
          exact ins_moment_zero f m t p ((a, q) :: l)
        · have hi :
              Grid.index (ins t p ((a, q) :: l)) s =
                Grid.index ((a, q) :: l) s + 1 := by
            simp only [ins, if_pos hta, Grid.index, if_neg hst]
          rw [hi]
          simp only [ins, if_pos hta, Grid.moment]
          funext x
          simp only [sub_self, smul_zero, tiltStep_zero]
      · by_cases hte : t = a
        · simp only [ins, if_neg hta, if_pos hte]
        · by_cases hsa : s < a
          · have hi₁ : Grid.index (ins t p ((a, q) :: l)) s = 0 := by
              simp [ins, hta, hte, Grid.index, hsa]
            have hi₂ : Grid.index ((a, q) :: l) s = 0 := by
              simp [Grid.index, hsa]
            rw [hi₁, hi₂]
            exact ins_moment_zero f m t p ((a, q) :: l)
          · simp only [ins, if_neg hta, if_neg hte, Grid.index,
              if_neg hsa, Grid.moment, ins_recursion, ih]

private lemma zero_psd : (0 : Mat k).PosSemidef := by
  simp [Matrix.PosSemidef, Matrix.IsHermitian]

private lemma ins_after (t : ℝ) :
    ∀ (l : Grid k) (t₀ : ℝ) (p : Mat k),
      Grid.After t₀ p l → t₀ < t → t < 1 →
        Grid.After t₀ p (ins t p l)
  | [], t₀, p, _, ht₀, ht₁ => by
      simp only [ins, Grid.After]
      refine ⟨ht₀, ht₁, ?_, trivial⟩
      simpa only [sub_self] using (zero_psd (k := k))
  | (a, q) :: l, t₀, p, hl, ht₀, ht₁ => by
      change t₀ < a ∧ a < 1 ∧ (q - p).PosSemidef ∧ Grid.After a q l at hl
      rcases hl with ⟨ha₀, ha₁, hqp, htail⟩
      by_cases hta : t < a
      · simp only [ins, if_pos hta, Grid.After]
        refine ⟨ht₀, ht₁, ?_, hta, ha₁, hqp, htail⟩
        simpa only [sub_self] using (zero_psd (k := k))
      · by_cases hte : t = a
        · simp only [ins, if_neg hta, if_pos hte, Grid.After]
          exact ⟨ha₀, ha₁, hqp, htail⟩
        · have hat : a < t := by
            rcases lt_trichotomy t a with h | h | h
            · exact False.elim (hta h)
            · exact False.elim (hte h)
            · exact h
          simp only [ins, if_neg hta, if_neg hte, Grid.After]
          exact ⟨ha₀, ha₁, hqp, ins_after t l a q htail hat ht₁⟩

private lemma ins_valid {l : Grid k} (hl : l.Valid) (t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) : (ins t 0 l).Valid := by
  cases l with
  | nil =>
      simp only [ins, Grid.Valid, Grid.After]
      exact ⟨ht₀, ht₁, zero_psd, trivial⟩
  | cons aq l =>
      rcases aq with ⟨a, q⟩
      change 0 ≤ a ∧ a < 1 ∧ q.PosSemidef ∧ Grid.After a q l at hl
      rcases hl with ⟨ha₀, ha₁, hq, htail⟩
      by_cases hta : t < a
      · simp only [ins, if_pos hta, Grid.Valid, Grid.After]
        refine ⟨ht₀, ht₁, zero_psd, hta, ha₁, ?_, htail⟩
        simpa only [sub_zero] using hq
      · by_cases hte : t = a
        · simp only [ins, if_neg hta, if_pos hte, Grid.Valid]
          exact ⟨ha₀, ha₁, hq, htail⟩
        · have hat : a < t := by
            rcases lt_trichotomy t a with h | h | h
            · exact False.elim (hta h)
            · exact False.elim (hte h)
            · exact h
          simp only [ins, if_neg hta, if_neg hte, Grid.Valid]
          exact ⟨ha₀, ha₁, hq, ins_after t l a q htail hat ht₁⟩

private lemma refines_refl (ν : FiniteLaw k) {l : Grid k} (hl : l.Valid) :
    Grid.Refines ν l l :=
  ⟨hl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩

private lemma refines_trans {ν : FiniteLaw k} {l r u : Grid k}
    (hr : Grid.Refines ν l r) (hu : Grid.Refines ν r u) :
    Grid.Refines ν l u where
  valid := hu.valid
  path := hu.path.trans hr.path
  last := hu.last.trans hr.last
  objective := fun h => (hu.objective h).trans (hr.objective h)
  moment := fun h s hs => (hu.moment h s hs).trans (hr.moment h s hs)

private lemma ins_refines (ν : FiniteLaw k) {l : Grid k} (hl : l.Valid)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    Grid.Refines ν l (ins t 0 l) where
  valid := ins_valid hl t ht₀ ht₁
  path := by
    simp only [Grid.path, ins_valueAt]
  last := ins_last t 0 l
  objective := fun h => by
    simp only [FiniteLaw.objective, ins_recursion]
  moment := fun h s _ => by
    simp only [FiniteLaw.spinMoment, ins_moment]

private lemma mem_times_ins (u t : ℝ) (p : Mat k) (l : Grid k) :
    u ∈ (ins t p l).map Prod.fst ↔ u = t ∨ u ∈ l.map Prod.fst := by
  induction l generalizing p with
  | nil => simp [ins]
  | cons aq l ih =>
      rcases aq with ⟨a, q⟩
      by_cases hta : t < a
      · simp [ins, hta]
      · by_cases hte : t = a
        · subst t
          simp [ins]
        · simp [ins, hta, hte, ih, or_assoc, or_left_comm, or_comm]

private def insertTimes : List ℝ → Grid k → Grid k
  | [], l => l
  | t :: ts, l => ins t 0 (insertTimes ts l)

private lemma insertTimes_refines (ν : FiniteLaw k) (l : Grid k) (hl : l.Valid) :
    ∀ ts : List ℝ, (∀ t ∈ ts, 0 ≤ t ∧ t < 1) →
      Grid.Refines ν l (insertTimes ts l)
  | [], _ => refines_refl ν hl
  | t :: ts, ht => by
      have htail : Grid.Refines ν l (insertTimes ts l) :=
        insertTimes_refines ν l hl ts (fun u hu => ht u (by simp [hu]))
      have ht' : 0 ≤ t ∧ t < 1 := ht t (by simp)
      exact refines_trans htail (ins_refines ν htail.valid t ht'.1 ht'.2)

private lemma mem_times_insertTimes (u : ℝ) (ts : List ℝ) (l : Grid k) :
    u ∈ (insertTimes ts l).map Prod.fst ↔ u ∈ ts ∨ u ∈ l.map Prod.fst := by
  induction ts with
  | nil => simp [insertTimes]
  | cons t ts ih =>
      simp only [insertTimes, mem_times_ins, ih, List.mem_cons]
      tauto

private lemma after_times :
    ∀ (l : Grid k) (t : ℝ) (p : Mat k), Grid.After t p l →
      (∀ u ∈ l.map Prod.fst, t < u ∧ u < 1) ∧
        (l.map Prod.fst).Pairwise (fun a b => a < b)
  | [], _, _, _ => by simp
  | (a, q) :: l, t, p, hl => by
      change t < a ∧ a < 1 ∧ (q - p).PosSemidef ∧ Grid.After a q l at hl
      rcases hl with ⟨hta, ha₁, _, htail⟩
      rcases after_times l a q htail with ⟨hm, hpw⟩
      change (∀ u ∈ a :: l.map Prod.fst, t < u ∧ u < 1) ∧
        (a :: l.map Prod.fst).Pairwise (fun a b => a < b)
      constructor
      · intro u hu
        rcases List.mem_cons.mp hu with hu | hu
        · subst u
          exact ⟨hta, ha₁⟩
        · exact ⟨lt_trans hta (hm u hu).1, (hm u hu).2⟩
      · exact List.pairwise_cons.mpr ⟨fun u hu => (hm u hu).1, hpw⟩

private lemma valid_times {l : Grid k} (hl : l.Valid) :
    (∀ u ∈ l.map Prod.fst, 0 ≤ u ∧ u < 1) ∧
      (l.map Prod.fst).Pairwise (fun a b => a < b) := by
  cases l with
  | nil => simp
  | cons aq l =>
      rcases aq with ⟨a, q⟩
      change 0 ≤ a ∧ a < 1 ∧ q.PosSemidef ∧ Grid.After a q l at hl
      rcases hl with ⟨ha₀, ha₁, _, htail⟩
      rcases after_times l a q htail with ⟨hm, hpw⟩
      change (∀ u ∈ a :: l.map Prod.fst, 0 ≤ u ∧ u < 1) ∧
        (a :: l.map Prod.fst).Pairwise (fun a b => a < b)
      constructor
      · intro u hu
        rcases List.mem_cons.mp hu with hu | hu
        · subst u
          exact ⟨ha₀, ha₁⟩
        · exact ⟨le_trans ha₀ (le_of_lt (hm u hu).1), (hm u hu).2⟩
      · exact List.pairwise_cons.mpr ⟨fun u hu => (hm u hu).1, hpw⟩

private lemma sorted_times_unique :
    ∀ xs ys : List ℝ,
      xs.Pairwise (fun a b => a < b) →
      ys.Pairwise (fun a b => a < b) →
      (∀ t, t ∈ xs ↔ t ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, hm => by
      exfalso
      simpa using (hm b).2 (by simp)
  | a :: xs, [], _, _, hm => by
      exfalso
      simpa using (hm a).1 (by simp)
  | a :: xs, b :: ys, hx, hy, hm => by
      rcases List.pairwise_cons.mp hx with ⟨ha, hxs⟩
      rcases List.pairwise_cons.mp hy with ⟨hb, hys⟩
      have hab : a = b := by
        have hamem := (hm a).1 (by simp)
        have hbmem := (hm b).2 (by simp)
        simp only [List.mem_cons] at hamem hbmem
        rcases hamem with hab | hamem
        · exact hab
        · rcases hbmem with hba | hbmem
          · exact hba.symm
          · exact False.elim (lt_asymm (ha b hbmem) (hb a hamem))
      subst b
      apply congrArg (List.cons a)
      apply sorted_times_unique xs ys hxs hys
      intro t
      constructor
      · intro ht
        have hmem := (hm t).1 (by simp [ht])
        rcases List.mem_cons.mp hmem with h | h
        · subst t
          exact False.elim ((lt_irrefl a) (ha a ht))
        · exact h
      · intro ht
        have hmem := (hm t).2 (by simp [ht])
        rcases List.mem_cons.mp hmem with h | h
        · subst t
          exact False.elim ((lt_irrefl a) (hb a ht))
        · exact h

private lemma head_zero {l : Grid k} (hl : l.Valid)
    (hzero : (0 : ℝ) ∈ l.map Prod.fst) :
    ∃ q t, l = (0, q) :: t := by
  cases l with
  | nil => simp at hzero
  | cons aq l =>
      rcases aq with ⟨a, q⟩
      change 0 ≤ a ∧ a < 1 ∧ q.PosSemidef ∧ Grid.After a q l at hl
      rcases hl with ⟨ha₀, _, _, htail⟩
      change (0 : ℝ) ∈ a :: l.map Prod.fst at hzero
      have ha : a = 0 := by
        rcases List.mem_cons.mp hzero with h | h
        · exact h.symm
        · have hlt : a < 0 := (after_times l a q htail).1 0 h |>.1
          exact False.elim ((not_lt_of_ge ha₀) hlt)
      subst a
      exact ⟨q, l, rfl⟩

end Grid

theorem Grid.common_times (ν : FiniteLaw k) {l l' : Grid k} (hl : l.Valid) (hl' : l'.Valid) :
    ∃ r r' : Grid k, Grid.Refines ν l r ∧ Grid.Refines ν l' r' ∧
      r.map Prod.fst = r'.map Prod.fst ∧ ∃ q t, r = (0, q) :: t := by
  let ts : List ℝ := 0 :: l'.map Prod.fst
  let ts' : List ℝ := 0 :: l.map Prod.fst
  let r : Grid k := Grid.insertTimes ts l
  let r' : Grid k := Grid.insertTimes ts' l'
  have ht : ∀ u ∈ ts, 0 ≤ u ∧ u < 1 := by
    intro u hu
    change u ∈ (0 : ℝ) :: l'.map Prod.fst at hu
    rcases List.mem_cons.mp hu with hu | hu
    · subst u
      exact ⟨le_rfl, zero_lt_one⟩
    · exact (Grid.valid_times hl').1 u hu
  have ht' : ∀ u ∈ ts', 0 ≤ u ∧ u < 1 := by
    intro u hu
    change u ∈ (0 : ℝ) :: l.map Prod.fst at hu
    rcases List.mem_cons.mp hu with hu | hu
    · subst u
      exact ⟨le_rfl, zero_lt_one⟩
    · exact (Grid.valid_times hl).1 u hu
  have hr : Grid.Refines ν l r :=
    Grid.insertTimes_refines ν l hl ts ht
  have hr' : Grid.Refines ν l' r' :=
    Grid.insertTimes_refines ν l' hl' ts' ht'
  refine ⟨r, r', hr, hr', ?_, ?_⟩
  · apply Grid.sorted_times_unique _ _
      (Grid.valid_times hr.valid).2 (Grid.valid_times hr'.valid).2
    intro u
    change (u ∈ (Grid.insertTimes ts l).map Prod.fst ↔
      u ∈ (Grid.insertTimes ts' l').map Prod.fst)
    rw [Grid.mem_times_insertTimes, Grid.mem_times_insertTimes]
    simp only [ts, ts', List.mem_cons]
    tauto
  · apply Grid.head_zero hr.valid
    change (0 : ℝ) ∈ (Grid.insertTimes ts l).map Prod.fst
    rw [Grid.mem_times_insertTimes]
    exact Or.inl (by simp [ts])

end SpinGlass
