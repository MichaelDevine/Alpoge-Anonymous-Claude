module
public import Proofs.Galois.GaloisNumberFieldEnnrealEq2
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Matrix.MatrixSubmoduleLogEq

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem log_card_le_of_matrix_lem_15 {S S' : h.W.M.Sub κ} (hS : h.W.AuxNs457 S) (hS' : h.W.AuxNs457 S') (hle : S' ≤ S)
    (g : Matrix κ' κ (𝓞 L)) (hg : Function.Injective (aux_decl_305 h.ω g).mulVec) {N : ℕ} (hN : 1 ≤ N)
    (h_step_26496 : matrixDef_16 (aux_sym_9362 ℚ (aux_decl_305 h.ω g)) N) :
    h.auxDef_6549 S - h.auxDef_6549 S' - (aux_sym_3844.aux_sym_6360 S - aux_sym_3844.aux_sym_6360 S') * Real.log N -
        3 * aux_sym_9945 (Fintype.card κ + 2 * Fintype.card κ') -
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D) ≤
      h.auxDef_6549 (S.map (toF g)) - h.auxDef_6549 (S'.map (toF g)) := by
  have h_step_5657 : ∀ T : h.W.M.Sub κ, h.e κ' (T.map (toF g)) = aux_sym_279.aux_sym_4418 (aux_decl_305 h.ω g) (h.e κ T) := by
    intro T
    rw [h.e_map, eq_of_matrix_lem_641 h.ω h.b h.b_eq]
  have key := aux_sym_9833.log_card_le_of_matrix_lem_6 h.deg (h.aux_sym_10175 S hS) (h.aux_sym_10175 S' hS') (OrderHomClass.mono (h.e κ) hle)
    (aux_decl_305 h.ω g) hg hN h_step_26496
  rw [h.card_fld_10, h.card_fld_10, Fintype.card_prod, Fintype.card_prod] at key
  have aux_sym_8036 : Nonempty h.D := h.ω.index_nonempty
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos
  have aux_sym_6613 : aux_sym_9945 (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      (Fintype.card h.D : ℝ) * (aux_sym_9945 (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
    have hc : Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
        (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D := by ring
    rw [hc]
    unfold aux_sym_9945
    rcases Nat.eq_zero_or_pos (Fintype.card κ + 2 * Fintype.card κ') with h0 | h0
    · have h_step_51736 : (Fintype.card κ : ℝ) + 2 * Fintype.card κ' = 0 := by exact_mod_cast h0
      rw [h0]
      simp [h_step_51736]
    · have h_step_51736 : (0 : ℝ) < Fintype.card κ + 2 * Fintype.card κ' := by exact_mod_cast h0
      push_cast
      rw [show (2 : ℝ) * ((Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D) =
          (2 * (Fintype.card κ + 2 * Fintype.card κ')) * Fintype.card h.D  by ring,
        Real.log_mul (by positivity) hd.ne']
      ring
  rw [aux_sym_6613] at key
  unfold auxDef_6549
  rw [h_step_5657 S, h_step_5657 S']
  have aux_sym_2075 := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) - h.deg.deg (h.e κ S') -
          (Fintype.card h.D * aux_sym_3844.aux_sym_6360 S - Fintype.card h.D * aux_sym_3844.aux_sym_6360 S') * Real.log N -
          3 * ((Fintype.card h.D : ℝ) * (aux_sym_9945 (Fintype.card κ + 2 * Fintype.card κ') +
            (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)))) /
          Fintype.card h.D := by
        field_simp
        ring
    _ ≤ _ := aux_sym_2075
    _ = _ := by ring

end Ext

end aux_sym_9833.Field
