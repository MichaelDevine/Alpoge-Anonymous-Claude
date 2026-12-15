import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs3364FrameZmodZmod218

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

theorem combinatorics_graph_eq_lem_3830 {Γ : Type} (g h : SchemesCurvesNs400) (X : towerBound → Γ) : convex_measure_eq_lem_1760 (g * h * g⁻¹) (convex_measure_eq_lem_1760 g X) = convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

theorem combinatorics_graph_eq_lem_5684 : IsCoreArithmeticEqPred2048 := by
  intro core_arithmetic_prop_lem_3032 A d n ι _ _ S dep F z g y e p p' m hloc hoff h_coeff_eq_hyp_48
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_22340, h_step_hyp_41474, h_step_hyp_3850, -⟩ := core_arithmetic_prop_lem_3032.var
  obtain ⟨B, hB, hP⟩ := h_coeff_eq_hyp_48
  refine ⟨B, hB, fun P h_step_hyp_48220 h_le_hyp_15198 E hE => ?_⟩
  have h_le_hyp_1368 := h_step_hyp_22340 _ (convexMeasureDef_90 g F) (G.matrix_linear_exists_lem dep z F) _ p p' (h_step_hyp_41474 _ F E p hE hloc g) hoff
  let Φ := zmodZmodDef_218 (dep := dep) (N := (P : ℕ) ^ n) (fun _ => 1) (fun l => ((-z l : ℤ) : ZMod ((P : ℕ) ^ n)))
  have hΦ : Function.Surjective Φ := surj_prop_of_zmod_lem _ _ fun _ => isUnit_one
  have hcast : ∀ ω, Φ (fun α => ((G.matrix_linear_exists_lem dep z F α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((F α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    rcases α with ⟨β, _ | _⟩
    · show (((F (β, false) + z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) • F (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) +
          ((-z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℤ) : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) =
        ((F (β, false) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · show (1 : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) = ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P h_step_hyp_48220 h_le_hyp_15198 _ (h_step_hyp_3850 _ (G.matrix_linear_exists_lem dep z F) (fun α => convex_measure_eq_lem_1760 g (E α)) (p + p') F Φ h_le_hyp_1368 hΦ hcast)
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := by
      refine hw _ fun β => ?_
      funext ω
      show Φ (fun α => convex_measure_eq_lem_1760 g (E α) ((g * h * g⁻¹).1.symm ω)) β = Φ (fun α => convex_measure_eq_lem_1760 g (E α) ω) β
      refine congrArg (fun v => Φ v β) (funext fun α => ?_)
      exact congrFun ((combinatorics_graph_eq_lem_3830 g h (E α)).trans (congrArg (convex_measure_eq_lem_1760 g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rw [show A.primeDef_126 P (g⁻¹ • y) = g⁻¹ • A.primeDef_126 P y from MatrixLinearNs110.convex_measure_eq_lem_7158 P g⁻¹ y, _root_.dist_smul]
    exact hd

end Arithmetic2.E.CoreArithmeticNs3364
