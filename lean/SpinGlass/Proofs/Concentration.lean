-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Relabel
import Mathlib.Tactic.Positivity

/-! Exponential suppression from scalar pressure convergence and the
Gaussian exponential moment inequality for Lipschitz functions. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset

namespace SpinGlass

def noiseDist (N : Network) (x y : Noise N) := Real.sqrt (∑ p, (x p - y p)^2)

def EuclideanLip (N : Network) (F : Noise N → ℝ) (K : ℝ) :=
  ∀ x y, |F x - F y| ≤ K * noiseDist N x y

/-- Gaussian concentration in moment-generating function form. -/
def GaussianMgf (N : Network) :=
  ∀ (F : Noise N → ℝ) (K : ℝ), 0 ≤ K → EuclideanLip N F K →
    Integrable F (noiseLaw N) ∧
    ∀ t : ℝ, 0 < t → Integrable (fun g => Real.exp (t*F g)) (noiseLaw N) ∧
      (∫ g, Real.exp (t*F g) ∂noiseLaw N) ≤
        Real.exp (t * (∫ g, F g ∂noiseLaw N) + t^2*K^2/2)

def pairZ (β : ℝ) (N : Network) (A : Finset (PairSpin N)) (g : Noise N) :=
  ∑ σ ∈ A, Real.exp (energy β N g σ.1 + energy β N g σ.2)

def logZ (β : ℝ) (N : Network) (A : Finset (PairSpin N)) (g : Noise N) :=
  Real.log (pairZ β N A g)

def logRatio (β : ℝ) (N : Network) (A : Finset (PairSpin N)) (g : Noise N) :=
  logZ β N A g - logZ β N univ g

variable {N : Network} {β : ℝ} {A : Finset (PairSpin N)}

theorem energy_lip (hβ : 0 ≤ β) (N : Network) (σ : Spin N) :
    EuclideanLip N (fun g => energy β N g σ) (β * Real.sqrt N.n) := by
  intro x y
  have coeff (p : Site N × Site N) : |bond N x σ p - bond N y σ p| ≤
      Real.sqrt (N.S p.1 p.2) * |x p - y p| := by
    unfold bond
    split
    · have hs (i) : |signVal (σ i)| = 1 := by unfold signVal; split <;> norm_num
      rw [← sub_mul,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_mul,hs,hs,
        abs_of_nonneg (Real.sqrt_nonneg _),mul_one,mul_one]
    · rw [sub_self,abs_zero]
      positivity
  have hnorm : (∑ p : Site N × Site N, Real.sqrt (N.S p.1 p.2)^2) = (N.n:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [Real.sq_sqrt (N.nonneg _ _),N.row,Site]
  dsimp only
  rw [energy_eq,energy_eq,← mul_sub,abs_mul,abs_of_nonneg hβ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hβ
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => coeff i)).trans ?_)
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun p : Site N × Site N => Real.sqrt (N.S p.1 p.2)) (fun p => |x p - y p|)
  simpa only [hnorm,sq_abs,noiseDist] using h

theorem pairZ_positive (β : ℝ) (hA : A.Nonempty) (g : Noise N) :
    0 < pairZ β N A g := sum_pos (fun _ _ => Real.exp_pos _) hA

private theorem logZ_diff (hβ : 0 ≤ β) (hA : A.Nonempty) (x y : Noise N) :
    logZ β N A x - logZ β N A y ≤ (2 * (β * Real.sqrt N.n)) * noiseDist N x y := by
  let K := 2 * (β * Real.sqrt N.n) * noiseDist N x y
  have hu : pairZ β N A x ≤ Real.exp K * pairZ β N A y := by
    unfold pairZ
    rw [mul_sum]
    refine sum_le_sum fun σ _ => ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have h1 := (abs_le.mp (energy_lip hβ N σ.1 x y)).2
    have h2 := (abs_le.mp (energy_lip hβ N σ.2 x y)).2
    unfold K
    linarith only [h1,h2]
  have hh := Real.log_le_log (pairZ_positive β hA x) hu
  rw [Real.log_mul (Real.exp_pos _).ne' (pairZ_positive β hA y).ne',Real.log_exp] at hh
  exact sub_le_iff_le_add.mpr hh

theorem logZ_lip (hβ : 0 ≤ β) (hA : A.Nonempty) :
    EuclideanLip N (logZ β N A) (2 * (β * Real.sqrt N.n)) := by
  intro x y
  have hy := logZ_diff hβ hA y x
  have hd : noiseDist N y x = noiseDist N x y := by
    unfold noiseDist
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [hd] at hy
  exact abs_le.mpr ⟨by linarith only [hy],logZ_diff hβ hA x y⟩

theorem logRatio_lip (hβ : 0 ≤ β) (hA : A.Nonempty) :
    EuclideanLip N (logRatio β N A) (4 * (β * Real.sqrt N.n)) := by
  intro x y
  have h1 := abs_le.mp (logZ_lip hβ hA x y)
  have h2 := abs_le.mp (logZ_lip hβ (N := N) (A := univ) univ_nonempty x y)
  unfold logRatio
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem ratio_prob (β : ℝ) (hA : A.Nonempty) (g : Noise N) :
    (∑ σ ∈ A, weight β N σ g) = Real.exp (logRatio β N A g) := by
  have hz : pairZ β N univ g =
      (∑ σ, Real.exp (energy β N g σ)) * (∑ σ, Real.exp (energy β N g σ)) := by
    unfold pairZ
    rw [Fintype.sum_prod_type,sum_mul_sum]
    simp only [Real.exp_add]
  unfold logRatio logZ
  rw [Real.exp_sub,Real.exp_log (pairZ_positive β hA g),
    Real.exp_log (pairZ_positive β univ_nonempty g),hz,pairZ,sum_div]
  simp only [weight,gibbs,div_mul_div_comm,Real.exp_add]

theorem ratio_nonpos (β : ℝ) (hA : A.Nonempty) (g : Noise N) : logRatio β N A g ≤ 0 := by
  unfold logRatio logZ
  apply sub_nonpos.mpr
  apply Real.log_le_log (pairZ_positive β hA g)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)

theorem prob_mgf (hβ : 0 ≤ β) (hG : GaussianMgf N) (hA : A.Nonempty)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    probability β N A ≤ Real.exp (t * ((pressure β N A - pressure β N univ) * N.n) +
        t^2 * (4 * (β * Real.sqrt N.n))^2 / 2) := by
  obtain ⟨hint,hbound⟩ := (hG _ _ (by positivity) (logRatio_lip hβ hA)).2 t ht
  have hZ := (hG _ _ (by positivity) (logZ_lip hβ hA)).1
  have hAll := (hG _ _ (by positivity) (logZ_lip hβ (A := univ) univ_nonempty)).1
  have hn : (N.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.positive.ne'
  have hr : (∫ g, logRatio β N A g ∂noiseLaw N) =
      (pressure β N A - pressure β N univ) * N.n := by
    unfold logRatio
    rw [integral_sub hZ hAll,pressure,pressure,← sub_div,div_mul_cancel₀ _ hn]
    rfl
  rw [hr] at hbound
  unfold probability annealed
  rw [← integral_finsetSum _ (fun σ _ => weight_integrable β N σ)]
  refine le_trans (integral_mono (integrable_finsetSum _ (fun σ _ => weight_integrable β N σ))
    hint ?_) hbound
  intro g
  dsimp only
  rw [ratio_prob β hA,Real.exp_le_exp]
  exact le_mul_of_le_one_left (ratio_nonpos β hA g) ht'


def scalarPressure (β : ℝ) (N : Network) :=
  (∫ g, Real.log (∑ σ : Spin N, Real.exp (energy β N g σ)) ∂noiseLaw N) / N.n

theorem unrestricted (β : ℝ) (N : Network) :
    pressure β N univ = 2 * scalarPressure β N := by
  have h (g : Noise N) : logZ β N univ g =
      2 * Real.log (∑ σ : Spin N, Real.exp (energy β N g σ)) := by
    have hz : pairZ β N univ g =
        (∑ σ, Real.exp (energy β N g σ)) * (∑ σ, Real.exp (energy β N g σ)) := by
      unfold pairZ
      rw [Fintype.sum_prod_type,sum_mul_sum]
      simp only [Real.exp_add]
    rw [logZ,hz,Real.log_mul (partition_pos β N g).ne' (partition_pos β N g).ne',two_mul]
  change (∫ g, logZ β N univ g ∂noiseLaw N) / N.n = _
  simp_rw [h]
  rw [integral_const_mul,scalarPressure,mul_div_assoc]

theorem pressure_suppression {P : ℝ} {Ns : ℕ → Network} (hβ : 1 < β)
    (hg : ∀ m, GaussianMgf (Ns m))
    (hp : Tendsto (fun m => scalarPressure β (Ns m)) atTop (𝓝 P)) :
    Concentration β P Ns := by
  intro δ hδ
  have hb : 0 < β := zero_lt_one.trans hβ
  let t := min 1 (δ / (32 * β^2))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hscale : t * (32 * β^2) ≤ δ :=
    (le_div_iff₀ (by positivity : (0:ℝ) < 32 * β^2)).mp (min_le_right _ _)
  refine ⟨t*δ/4, by positivity, ?_⟩
  filter_upwards [hp.eventually_const_lt (show P - δ / 4 < P by linarith)] with m hm
  intro A hn hA
  refine (prob_mgf hb.le (hg m) hn ht ht1).trans (Real.exp_le_exp.mpr ?_)
  rw [unrestricted,mul_pow (4:ℝ),mul_pow β,Real.sq_sqrt (Nat.cast_nonneg _)]
  have he : pressure β (Ns m) A - 2 * scalarPressure β (Ns m) ≤ -δ / 2 := by
    linarith only [hA,hm]
  have htn := mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) (Ns m).n)
  linarith only [mul_le_mul_of_nonneg_left he htn,mul_le_mul_of_nonneg_left hscale htn]

end SpinGlass
