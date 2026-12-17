import Proofs.NumberField.NumberFieldMatrixLog5

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 AuxStruct26 AuxStruct26.Sub

theorem aux_lem_23515 (aux_sym_2528 : AuxNs5940) : matrixDef_303 := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : aux_sym_9362 A.F s * aux_sym_9362 A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - aux_sym_9362 A.F t * aux_sym_9362 A.F s = aux_sym_9362 A.F (1 - t * s) := by
    ext i j
    simp [aux_sym_9362, Matrix.mul_apply, Matrix.one_apply]
  have h_step_5657 : S.map (aux_sym_9362 A.F t) = (⊤ ⊓ S.aux_sym_254 (aux_sym_9362 A.F s)) ⊓ Sub.aux_sym_254 (aux_sym_9362 A.F (1 - t * s)) ⊥ := by
    rw [aux_eq_lem_11470 hc, top_inf_eq, inf_comm, e]
  have h_step_36098 : A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t)) ≤ (A.B.aux_sym_2528 ℓ S).map t := by
    rw [h_step_5657, (aux_sym_2528 A ℓ (1 - t * s) _).2.2.1, A.B.aux_sym_4424, aux_eq_lem_11470 h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.aux_sym_68 ℓ).T.aux_sym_7315 h_step_36098

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
