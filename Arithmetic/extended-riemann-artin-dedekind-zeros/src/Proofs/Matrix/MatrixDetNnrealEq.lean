module

public import Proofs.General.NnrealIInf
public import Proofs.Matrix.MatrixDetFinset21

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_1256

theorem aux_eq_lem_4151 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (v : Fin k) (a : ℤ) (e : ℕ) :
    AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.auxDef_4167 (E.g v 0 0) (E.g v 0 1) e) (auxDef_3330 E v (a + 1) (e + 1)) = auxDef_3330 E v a e := by
  have hg := E.det v
  have hu : E.g v * (E.g v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)
  have h_step_44196 : E.g v 0 0 * (E.g v)⁻¹ 0 0 + E.g v 0 1 * (E.g v)⁻¹ 1 0 = 1 := by
    have := congrFun (congrFun hu 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have aux_sym_3145 : E.g v 0 0 * (E.g v)⁻¹ 0 1 + E.g v 0 1 * (E.g v)⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hu 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  show AuxStruct26.Sub.aux_sym_254 _ (AuxStruct26.Sub.map (aux_sym_10033.matrixDef_277 (E.g v) (e + 1)) (auxDef_11922 (E.z v) (a + 1) (e + 1))) =
    AuxStruct26.Sub.map (aux_sym_10033.matrixDef_277 (E.g v) e) (auxDef_11922 (E.z v) a e)
  rw [of_matrix_det_lem_59 hg, h_step_44196, aux_sym_3145, aux_eq_lem_2010]

theorem aux_eq_lem_7821 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : ℚ}
    (h : α * E.g v 0 1 ≠ β * E.g v 0 0) :
    AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.auxDef_4167 α β e) (auxDef_3330 E v a (e + 1)) = auxDef_3330 E v a e := by
  have hg := E.det v
  have hb : α * (E.g v)⁻¹ 0 1 + β * (E.g v)⁻¹ 1 1 ≠ 0 := by
    have e1 : (E.g v)⁻¹ 0 1 = (E.g v).det⁻¹ * -E.g v 0 1 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    have e2 : (E.g v)⁻¹ 1 1 = (E.g v).det⁻¹ * E.g v 0 0 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    rw [e1, e2]
    have aux_sym_7858 : α * ((E.g v).det⁻¹ * -E.g v 0 1) + β * ((E.g v).det⁻¹ * E.g v 0 0) =
        (E.g v).det⁻¹ * (β * E.g v 0 0 - α * E.g v 0 1) := by ring
    rw [aux_sym_7858]
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm h))
  show AuxStruct26.Sub.aux_sym_254 _ (AuxStruct26.Sub.map (aux_sym_10033.matrixDef_277 (E.g v) (e + 1)) (auxDef_11922 (E.z v) a (e + 1))) =
    AuxStruct26.Sub.map (aux_sym_10033.matrixDef_277 (E.g v) e) (auxDef_11922 (E.z v) a e)
  rw [of_matrix_det_lem_59 hg, aux_eq_lem_13957 _ _ _ _ hb]

theorem aux_le_lem_3123 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (v : Fin k) (a : ℤ) (e : ℕ) (α β : ℚ) :
    AuxStruct26.Sub.map (aux_sym_10033.auxDef_4167 α β e) (auxDef_3330 E v a e) ≤ auxDef_3330 E v a (e + 1) := by
  have hg := E.det v
  rw [AuxStruct26.Sub.iff_of_matrix_lem_7]
  show AuxStruct26.Sub.map (aux_sym_10033.matrixDef_277 (E.g v) e) (auxDef_11922 (E.z v) a e) ≤
    AuxStruct26.Sub.aux_sym_254 _ (AuxStruct26.Sub.map (aux_sym_10033.matrixDef_277 (E.g v) (e + 1)) (auxDef_11922 (E.z v) a (e + 1)))
  rw [of_matrix_det_lem_59 hg]
  exact AuxStruct26.Sub.aux_lem_91 _ (aux_le_lem_10078 _ _ _ _ _)

end aux_sym_9833
