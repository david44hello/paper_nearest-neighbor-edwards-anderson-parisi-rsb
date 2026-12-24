-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfEnergyMono
public import SpinGlass.Proofs.HopfGridOrder

/-! The grid Hamiltonian is locally Lipschitz and increasing. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

variable {ξ : Mat k → ℝ}

private def gridBlockCLM (K : ℕ) (j : Fin K) :
    UGrid k K →L[ℝ] (Fin k → Fin k → ℝ) where
  toFun x a b := UGrid.block x j a b
  map_add' x y := by
    funext a b
    exact congrArg (fun A : Mat k => A a b) (UGrid.block_add x y j)
  map_smul' c x := by
    funext a b
    exact congrArg (fun A : Mat k => A a b) (UGrid.block_smul c x j)
  cont := UGrid.block_continuous j

private theorem gridEnergy_contDiff (h : XiGood ξ) (K : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (UGrid.energy ξ K) := by
  have hξ : ContDiff ℝ (⊤ : ℕ∞)
      (fun A : Fin k → Fin k → ℝ => ξ (Matrix.of A)) := h.smooth
  have hb (j : Fin K) :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun x : UGrid k K => fun a b : Fin k => UGrid.block x j a b) :=
    (gridBlockCLM (k := k) K j).contDiff
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun x : UGrid k K => (K : ℝ)⁻¹ * ∑ j : Fin K, ξ (UGrid.block x j))
  first
  | exact contDiff_const.mul (contDiff_sum fun j _ => hξ.comp (hb j))
  | fun_prop

theorem energy_continuous (h : XiGood ξ) (K : ℕ) :
    Continuous (UGrid.energy (k := k) ξ K) := by
  exact (gridEnergy_contDiff h K).continuous

theorem energy_locallyLipschitz (h : XiGood ξ) (K : ℕ) :
    LocallyLipschitzOn (UGrid.cone k K) (UGrid.energy ξ K) := by
  have hf : ContDiff ℝ 1 (UGrid.energy ξ K) :=
    (gridEnergy_contDiff h K).of_le (by simp)
  first
  | exact (hf.locallyLipschitz (by simp)).locallyLipschitzOn
  | exact (hf.locallyLipschitz (by simp)).locallyLipschitzOn _
  | exact hf.locallyLipschitz.locallyLipschitzOn
  | exact hf.locallyLipschitz.locallyLipschitzOn _

theorem energy_increasing (h : XiGood ξ) {K : ℕ} (hK : 0 < K) :
    DualIncreasing (UGrid.cone k K) (UGrid.energy ξ K) := by
  intro x hx y hy hxy
  rw [← UGrid.pathEnergy_lift hK ξ y, ← UGrid.pathEnergy_lift hK ξ x]
  exact pathEnergy_mono h
    (UGrid.lift_qinf hK hy)
    (UGrid.lift_qinf hK hx)
    (UGrid.dual_lift hK hxy)

end SpinGlass
