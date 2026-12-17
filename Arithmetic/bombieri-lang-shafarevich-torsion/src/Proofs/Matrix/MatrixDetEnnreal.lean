import Proofs.NumberField.NumberFieldMatrixEnnreal2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_10020 aux_sym_4249.AuxStruct26.Sub aux_sym_5167.aux_sym_10058

theorem aux_lem_9419 : auxDef_3878 := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : aux_sym_1536 g = (s, 1) := by simp [hg, aux_sym_1536]
  have idx : E.aux_sym_204 ((E.aux_sym_5734 : ℝ) - j) = j + 1 := by
    rw [AuxStruct29.aux_sym_204, show ((E.aux_sym_5734 : ℝ) - j : ℝ) = ((E.aux_sym_5734 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have aux_sym_3864 := AuxNs231.le_of_matrix_det_lem_42 E.toAuxStruct29 hk det (pt ▸ hs) ((E.aux_sym_5734 : ℝ) - j) (j + 1)
  rw [pt, E.aux_eq_lem_13012 hs, show E.aux_sym_228.step ((E.aux_sym_5734 : ℝ) - j) = E.aux_sym_7152 (j + 1) from congrArg E.aux_sym_7152 idx] at aux_sym_3864
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.aux_decl_973 (j + 1)).aux_sym_254 (matrixDef_277 g (j + 1)) ≤ (E.aux_sym_7152 (j + 1)).aux_sym_3864 g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, AuxStruct26.Sub.aux_lem_78]; exact aux_lem_427 _ (E.aux_le_lem_2179 le_rfl))
  have unit := (det_ne_zero_of_matrix_lem_22 det (j + 1)).isUnit
  have back : E.aux_decl_973 (j + 1) = ((E.aux_decl_973 (j + 1)).aux_sym_254 (matrixDef_277 g (j + 1))).map (matrixDef_277 g (j + 1)) := by
    rw [eq_of_matrix_lem_882 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), aux_eq_lem_255,
      Matrix.mul_nonsing_inv _ unit, aux_lem_27450]
  refine back.le.trans (aux_lem_91 _ ((low.trans aux_sym_3864).trans (aux_le_lem_1151 fun i => aux_sym_6440.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
