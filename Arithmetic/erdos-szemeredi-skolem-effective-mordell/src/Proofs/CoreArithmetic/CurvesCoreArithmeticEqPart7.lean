module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258
public import Proofs.ArtinGalois.CurvesTableMatrixSum28
public import Proofs.MatrixLinear.CurvesInj130

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open Polynomial Finset

theorem core_arithmetic_eq_lem_10716 : ArtinGaloisStruct572 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e
  refine ⟨{
    O := MatrixLinearNs2916.lin_indep_eq_lem Y e
    mat := MatrixLinearNs2916.matrixDef_360 Y e
    schemes_curves_eq_lem_248 := fun j _ hf => MatrixLinearNs2916.matrix_linear_mem_lem_900 j hf
    prop_fld_1608 := fun j f => MatrixLinearNs2916.matrix_linear_eq_lem_4480 e j f
    prop_fld_1478 := fun p => MatrixLinearNs2916.matrix_linear_mem_lem_2340 e p
    prop_fld_436 := fun p a b => MatrixLinearNs2916.matrix_linear_mem_lem_1794 e p a b
    prop_fld_1542 := fun p => MatrixLinearNs2916.matrix_linear_eq_lem_2224 e p }, fun p a b => ?_⟩
  have hmem := MatrixLinearNs2916.matrix_linear_mem_lem_2340 (Y := Y) e p
  simp only [CoreArithmeticNs1128.combinatorics_graph_ne_zero_of_fin_place_lem, hmem, ↓reduceDIte]
  change MatrixLinearNs2916.matrixDef_360 Y e (MatrixLinearNs2916.sumDef_174 Y e p) a b = _
  rw [MatrixLinearNs2916.sum_eq_lem_1590, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, MatrixLinearNs2916.matrix_linear_eq_lem_6426]
  rw [matrixSumDef_28, map_div₀, map_sum, map_sub, AlgHom.commutes, div_eq_inv_mul]
  congr 1
  · rw [← map_natCast (algebraMap k P.L)]
  · refine sum_congr rfl fun l _ => ?_
    rw [map_mul, AlgHom.commutes, ← map_natCast (algebraMap k P.L), aeval_algebraMap_apply_eq_algebraMap_eval]

end Corollaries.Curves
