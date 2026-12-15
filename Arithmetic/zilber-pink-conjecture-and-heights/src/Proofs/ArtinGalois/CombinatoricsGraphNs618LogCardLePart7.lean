module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLt
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.MatrixLinear.AnalyticZeroFreeElementsMatrixEq1254

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem log_card_le_of_matrix_inj_lem_2 {S S' : h.W.M.Sub κ} (hS : h.W.ConvexMeasureNs104 S) (hS' : h.W.ConvexMeasureNs104 S') (hle : S' ≤ S)
    (g : Matrix κ' κ (𝓞 L)) (hg : Function.Injective (matrixDef_8 h.ω g).mulVec) {N : ℕ} (hN : 1 ≤ N)
    (h_le_hyp_7400 : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω g)) N) :
    h.sumDef_304 S - h.sumDef_304 S' - (ConvexMeasureNs826.matrixLinearDef_900 S - ConvexMeasureNs826.matrixLinearDef_900 S') * Real.log N -
        3 * coreArithmeticDef_2634 (Fintype.card κ + 2 * Fintype.card κ') -
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D) ≤
      h.sumDef_304 (S.map (toF g)) - h.sumDef_304 (S'.map (toF g)) := by
  have h_step_hyp_6472 : ∀ T : h.W.M.Sub κ, h.e κ' (T.map (toF g)) = MatrixLinearNs110.IsAbsExistsPred156 (matrixDef_8 h.ω g) (h.e κ T) := by
    intro T
    rw [h.e_map, sum_eq_of_matrix_lem_196 h.ω h.b h.b_eq]
  have key := AnalyticZeroFree.log_card_le_of_matrix_inj_lem h.deg (h.finrank_prop_lem_20 S hS) (h.finrank_prop_lem_20 S' hS') (OrderHomClass.mono (h.e κ) hle)
    (matrixDef_8 h.ω g) hg hN h_le_hyp_7400
  rw [h.card_eq_fld, h.card_eq_fld, Fintype.card_prod, Fintype.card_prod] at key
  have coeff_ne_zero_of_val_lem : Nonempty h.D := h.ω.index_nonempty
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos
  have ideal_iff_lem_88 : coreArithmeticDef_2634 (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      (Fintype.card h.D : ℝ) * (coreArithmeticDef_2634 (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
    have hc : Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
        (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D := by ring
    rw [hc]
    unfold coreArithmeticDef_2634
    rcases Nat.eq_zero_or_pos (Fintype.card κ + 2 * Fintype.card κ') with h0 | h0
    · have h_deriv_hyp_28 : (Fintype.card κ : ℝ) + 2 * Fintype.card κ' = 0 := by exact_mod_cast h0
      rw [h0]
      simp [h_deriv_hyp_28]
    · have h_deriv_hyp_28 : (0 : ℝ) < Fintype.card κ + 2 * Fintype.card κ' := by exact_mod_cast h0
      push_cast
      rw [show (2 : ℝ) * ((Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D) =
          (2 * (Fintype.card κ + 2 * Fintype.card κ')) * Fintype.card h.D  by ring,
        Real.log_mul (by positivity) hd.ne']
      ring
  rw [ideal_iff_lem_88] at key
  unfold sumDef_304
  rw [h_step_hyp_6472 S, h_step_hyp_6472 S']
  have log_height_le_lem_26 := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) - h.deg.deg (h.e κ S') -
          (Fintype.card h.D * ConvexMeasureNs826.matrixLinearDef_900 S - Fintype.card h.D * ConvexMeasureNs826.matrixLinearDef_900 S') * Real.log N -
          3 * ((Fintype.card h.D : ℝ) * (coreArithmeticDef_2634 (Fintype.card κ + 2 * Fintype.card κ') +
            (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)))) /
          Fintype.card h.D := by
        field_simp
        ring
    _ ≤ _ := log_height_le_lem_26
    _ = _ := by ring

end Ext

end AnalyticZeroFree.Field
