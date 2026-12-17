import Proofs.MvPolynomial.MvpolyFinsetCard24
import Proofs.MvPolynomial.MvpolyPolyAlgHomEq28
import Proofs.MvPolynomial.MvpolyPolyComplex24
import Proofs.Valuation.ValuationPolyComplexLe
import Proofs.MvPolynomial.MvpolyPolyPrimeNe
import Proofs.Polynomial.PolyRingHomComplex2
import Proofs.MvPolynomial.MvpolyPolyComplex26
import Proofs.IntermediateField.IntermediateFieldPolyMatrixIff2
import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe13
import Proofs.MvPolynomial.MvpolyPolyMatrix82
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEqZero5
import Proofs.MvPolynomial.MvpolyPolySubmodule49

set_option autoImplicit false
namespace aux_sym_4729.K.AuxNs366
theorem aux_le_lem_7129 : aux_sym_4970.aux_sym_3505 fun x y : ℝ => x ≤ y := ⟨fun _ => le_antisymm_iff, fun _ _ _ o => mul_le_mul_iff_left₀ (by positivity)⟩
theorem aux_sym_1298 : ringHomComplexNormDef := AuxNs6209.aux_sym_1298
theorem aux_sym_8548 : complexDef_149 := AuxNs6209.aux_sym_8548
theorem aux_sym_4696 : auxDef_9620 := AuxNs4807.aux_lem_2981 aux_sym_1298
theorem aux_decl_372 : finrankDef_7 := AuxNs4807.aux_lem_5462 aux_sym_1298
theorem aux_lem_5573 : auxDef_961 := AuxNs4807.aux_lem_20302 aux_sym_1298
theorem aux_lem_10622 : auxDef_12621 := aux_sym_4970.aux_lem_10622
theorem aux_lem_6265 : auxDef_5810 := aux_sym_4970.aux_lem_15294 (T := auxDef_4665) (fun _ => aux_le_lem_7129) fun _ _ => aux_sym_491.aux_sym_216
theorem aux_lem_23891 : auxDef_8317 := aux_sym_5849.aux_lem_23891
theorem aux_sym_5331 (K : Type) [Field K] : auxDef_4762 K := P.aux_sym_5331 K
theorem aux_sym_7063 : AuxNs3713 := P.aux_sym_7063
theorem aux_lem_6471 : auxDef_5996 := aux_sym_4970.aux_lem_6471
theorem aux_lem_12226 : auxDef_7849 := aux_sym_4970.aux_lem_25219 (T := auxDef_4665) (fun _ => aux_le_lem_7129) (fun _ _ => aux_sym_491.aux_sym_216) fun _ => aux_sym_4970.aux_decl_930
theorem aux_sym_7026 : auxDef_8298 := aux_sym_491.aux_sym_7026
theorem aux_sym_10587 : auxDef_13882 := aux_sym_6256.aux_sym_10587 aux_lem_6265 aux_lem_12226 aux_sym_8548 aux_sym_1298
theorem aux_decl_395 : aux_sym_9435 := AuxNs4118.aux_decl_395 aux_sym_1298
theorem aux_decl_397 : aux_sym_5670 := AuxNs4118.aux_decl_397 aux_sym_1298
theorem aux_lem_30067 : submoduleComplexCardDef := P.aux_lem_30067 aux_lem_6471 aux_sym_8548
theorem aux_sym_8293 : mvpolyMatrixSubmoduleDef_3 := aux_sym_9913.aux_sym_8293
theorem norm : auxDef_12942 := AuxStruct196.norm
end aux_sym_4729.K.AuxNs366
