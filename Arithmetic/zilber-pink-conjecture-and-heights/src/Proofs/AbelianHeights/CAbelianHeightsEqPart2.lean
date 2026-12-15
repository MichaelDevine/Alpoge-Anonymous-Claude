import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CInjExistsPred34
import Proofs.AbelianHeights.AbelianHeightsNs270Abs576

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.C

open WeierstrassCurve.Affine AbelianHeightsNs446.C.AbelianHeightsNs270

theorem abelian_heights_eq_lem_282 : AbelianHeightsNs446.C.IsInjExistsPred34 := by
  intro towerBound h_step_hyp_47390 _ _ _ _ _ φ l
  have hW : (CoreArithmeticNs2748 l).toAffine.map φ = (CoreArithmeticNs2748 (φ l)).toAffine := by
    ext <;> simp [CoreArithmeticNs2748, polynomial_rings_le_lem_2]
  have deriv_norm_integral_le_lem : ∀ x y : towerBound, (CoreArithmeticNs2748 l).toAffine.Nonsingular x y →
      (CoreArithmeticNs2748 (φ l)).toAffine.Nonsingular (φ x) ((fun _ y => φ y) x y) := by
    intro x y h
    rw [← hW]
    exact ((CoreArithmeticNs2748 l).toAffine.map_nonsingular φ.injective x y).2 h
  have hneg : ∀ x y : towerBound, (fun _ y => φ y) x ((CoreArithmeticNs2748 l).toAffine.negY x y) =
      (CoreArithmeticNs2748 (φ l)).toAffine.negY (φ x) ((fun _ y => φ y) x y) := by
    intro x y
    rw [← hW]
    exact ((CoreArithmeticNs2748 l).toAffine.map_negY φ x y).symm
  have h_step_hyp_49996 : ∀ x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 y2 : towerBound, (CoreArithmeticNs2748 l).toAffine.Equation x1 core_arithmetic_le_lem_1694 →
      (CoreArithmeticNs2748 l).toAffine.Equation core_arithmetic_le_lem_5742 y2 → ¬(x1 = core_arithmetic_le_lem_5742 ∧ core_arithmetic_le_lem_1694 = (CoreArithmeticNs2748 l).toAffine.negY core_arithmetic_le_lem_5742 y2) →
      (CoreArithmeticNs2748 (φ l)).toAffine.slope (φ x1) (φ core_arithmetic_le_lem_5742) ((fun _ y => φ y) x1 core_arithmetic_le_lem_1694) ((fun _ y => φ y) core_arithmetic_le_lem_5742 y2) =
        φ ((CoreArithmeticNs2748 l).toAffine.slope x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 y2) := by
    intro x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 y2 _ _ _
    rw [← hW]
    exact (CoreArithmeticNs2748 l).toAffine.map_slope φ x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 y2
  have h_step_hyp_36946 : ∀ x1 core_arithmetic_le_lem_5742 t : towerBound, φ ((CoreArithmeticNs2748 l).toAffine.addX x1 core_arithmetic_le_lem_5742 t) =
      (CoreArithmeticNs2748 (φ l)).toAffine.addX (φ x1) (φ core_arithmetic_le_lem_5742) (φ t) := by
    intro x1 core_arithmetic_le_lem_5742 t
    rw [← hW]
    exact ((CoreArithmeticNs2748 l).toAffine.map_addX φ x1 core_arithmetic_le_lem_5742 t).symm
  have h_step_hyp_55062 : ∀ x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 t : towerBound,
      (fun _ y => φ y) ((CoreArithmeticNs2748 l).toAffine.addX x1 core_arithmetic_le_lem_5742 t) ((CoreArithmeticNs2748 l).toAffine.addY x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 t) =
        (CoreArithmeticNs2748 (φ l)).toAffine.addY (φ x1) (φ core_arithmetic_le_lem_5742) ((fun _ y => φ y) x1 core_arithmetic_le_lem_1694) (φ t) := by
    intro x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 t
    rw [← hW]
    exact ((CoreArithmeticNs2748 l).toAffine.map_addY φ x1 core_arithmetic_le_lem_1694 core_arithmetic_le_lem_5742 t).symm
  have h_inj_hyp_142 : ∀ x : towerBound, Function.Injective ((fun _ y => φ y) x) := fun _ => φ.injective
  refine ⟨AddMonoidHom.mk' (absDef_576 φ (fun _ y => φ y) deriv_norm_integral_le_lem)
      (abelian_heights_prop_of_inj_lem_6 φ (fun _ y => φ y) φ deriv_norm_integral_le_lem hneg φ.injective h_inj_hyp_142 h_step_hyp_49996 h_step_hyp_36946 h_step_hyp_55062),
    inj_prop_lem_18 φ (fun _ y => φ y) deriv_norm_integral_le_lem φ.injective h_inj_hyp_142, fun x y h => ⟨deriv_norm_integral_le_lem x y h, rfl⟩⟩

end AbelianHeightsNs446.C
