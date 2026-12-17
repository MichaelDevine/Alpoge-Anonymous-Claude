import Proofs.NumberField.NumberFieldMatrixLog5

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 Matrix

namespace AuxNs4288

theorem injective_of_matrix_lem {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec := fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem eq_of_matrix_lem_181 {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • aux_sym_9362 F s) * aux_sym_9362 F g = 1 := by
  have hmul : aux_sym_9362 F s * aux_sym_9362 F g = (c : F) • 1 := by
    calc aux_sym_9362 F s * aux_sym_9362 F g = aux_sym_9362 F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [aux_sym_9362, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end AuxNs4288

theorem aux_lem_10578 (zero : AuxNs5133) : AuxNs4288 := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have h_step_5657 := A.dg.aux_sym_4418 g S hS (AuxNs4288.injective_of_matrix_lem hc hs)
  have aux_sym_5417 := mul_le_mul_of_nonneg_left (AuxNs5324.log_le_of_matrix_lem_7 hq) (aux_sym_3844.aux_le_lem_9167 S)
  rw [aux_sym_219, AuxStruct26.Sub.eq_of_matrix_lem_11 (AuxNs4288.eq_of_matrix_lem_181 hc hs), inf_bot_eq, (zero A).1]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
