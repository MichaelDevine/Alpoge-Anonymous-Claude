module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly64
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyInjective

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs6255

open Polynomial Finset

theorem aux_lem_13872 : auxDef_12341 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e
  refine ⟨{
    O := AuxNs6899.aux_decl_46 Y e
    mat := AuxNs6899.matrixAlgHomDef_3 Y e
    aux_sym_940 := fun j _ hf => AuxNs6899.aux_mem_lem_892 j hf
    fld_2041 := fun j f => AuxNs6899.aux_eq_lem_5346 e j f
    fld_1873 := fun p => AuxNs6899.aux_mem_lem_2306 e p
    fld_598 := fun p a b => AuxNs6899.aux_mem_lem_1751 e p a b
    trace_fld := fun p => AuxNs6899.trace_eq_lem_11 e p }, fun p a b => ?_⟩
  have hmem := AuxNs6899.aux_mem_lem_2306 (Y := Y) e p
  simp only [aux_sym_2892.aux_decl_420, hmem, ↓reduceDIte]
  change AuxNs6899.matrixAlgHomDef_3 Y e (AuxNs6899.auxDef_3540 Y e p) a b = _
  rw [AuxNs6899.sum_lem_151, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, AuxNs6899.aeval_eq_lem_76]
  rw [algHomEvalSumDef_5, map_div₀, map_sum, map_sub, AlgHom.commutes, div_eq_inv_mul]
  congr 1
  · rw [← map_natCast (algebraMap k P.L)]
  · refine sum_congr rfl fun l _ => ?_
    rw [map_mul, AlgHom.commutes, ← map_natCast (algebraMap k P.L), aeval_algebraMap_apply_eq_algebraMap_eval]

end AuxNs3019.AuxNs6255
