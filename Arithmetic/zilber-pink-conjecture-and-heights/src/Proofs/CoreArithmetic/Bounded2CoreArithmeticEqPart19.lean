import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs370
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90)

namespace CoreArithmeticNs2218

private theorem core_arithmetic_eq_lem_1788 {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    tac_step_4 S (absDef_178 a a) 0 = √2 * tac_step_4 S a 0 := by
  unfold tac_step_4 polynomialRingsDef_1168
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, absDef_178, matrixMatrixDef_4]
  ring

end CoreArithmeticNs2218

theorem core_arithmetic_eq_lem_13394 : IsCoreArithmeticEqPred1628 := by
  intro val_fld_2900 transfer val_fld_6316 val_fld_3450 core_arithmetic_eq_lem_6156 A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c IsConvexMeasureExistsPred82 hy hc
  obtain ⟨h_step_hyp_18200, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_1422, h_step_hyp_22618, -, -, -, h_step_hyp_36218, -⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  choose I hI using IsConvexMeasureExistsPred82.1
  obtain ⟨V, I', hdisj, hV⟩ := h_step_hyp_1422 (Finset.univ.biUnion I) z
  have h_step_hyp_41566 : ConvexMeasureNs2086 (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := h_step_hyp_22618 Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      IsConvexMeasureExistsPred82 (fun _ => le_rfl) (by simp [card_abs_prod_le_lem])
    simpa using h
  have h_subset_hyp_150 : ∀ β, Loc (V β) := fun β => h_step_hyp_41566.1 (.inr β)
  obtain ⟨g, hoff⟩ := h_step_hyp_36218 Z V 0 IsConvexMeasureExistsPred82.1 h_subset_hyp_150 (by rw [hV.2]; exact IsConvexMeasureExistsPred82.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have h_le_hyp_4054 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.prop_fld_278]) (by norm_num)
    omega
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := core_arithmetic_eq_lem_6156 K hK
  have h_step_hyp_13232 : K.ConvexMeasureNs408 c (g • y) := (witt_subspace_eq_of_mvpoly_poly_lem_350.mv g y h_step_hyp_18200.1).2.2.1 c h_step_hyp_18200
  have ht := transfer K.S y (g • y) (witt_subspace_eq_of_mvpoly_poly_lem_350.low c y h_step_hyp_18200 hQ) (witt_subspace_eq_of_mvpoly_poly_lem_350.low c (g • y) h_step_hyp_13232 hQ)
  refine ⟨g, V, h_step_hyp_41566, ⟨?_, ?_⟩, CoreArithmeticNs2218.core_arithmetic_eq_lem_1788 K.S a⟩
  · have h := witt_subspace_eq_of_mvpoly_poly_lem_350.box c c y (g • y) h_step_hyp_18200 h_step_hyp_13232 (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (val_fld_2900 K.S).mono ((val_fld_2900 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.core_arithmetic_le_lem_1576, hK.core_arithmetic_le_lem_5734]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.AbelianHeightsLogDerivNs P V w a (g • y) e (i * K.π) := by
        simpa using (val_fld_6316 K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 IsConvexMeasureExistsPred82.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := val_fld_3450 K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.mvpoly_poly_eq_lem_4 hP IsConvexMeasureExistsPred82.1 h_subset_hyp_150 hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.core_arithmetic_le_lem_2354])⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
