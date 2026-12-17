import Proofs.NumberField.NumberFieldPadicPolyMem2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq14
import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicLt
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix24
import Proofs.Padic.PadicMatrixDet8
import Proofs.Padic.PadicMatrixDetLe2
import Proofs.NumberField.NumberFieldMatrixSubmoduleLe5
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly103
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq31
import Proofs.Galois.GaloisNumberFieldValuationEq3
import Proofs.NumberField.NumberFieldPadicPolyMem
import Proofs.NumberField.NumberFieldPadicMatrix4
import Proofs.Padic.PadicPolyPrimeEq
import Proofs.Padic.PadicPolyMatrixMem2
import Proofs.NumberField.NumberFieldPadicMvpoly
import Proofs.NumberField.NumberFieldPadicMatrixLe
import Proofs.IntermediateField.IntermediateFieldPadicMatrixIff
import Proofs.Polynomial.PolyMatrixDetEq67
import Proofs.Padic.PadicPolyMatrixNeZero2
import Proofs.Polynomial.PolyMatrixLinearMapMem
import Proofs.Polynomial.PolyMatrixDetEq41
import Proofs.Polynomial.PolyMatrixFinrankLe6
import Proofs.IntermediateField.IntermediateFieldPolyMatrix19
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem6
import Proofs.Polynomial.PolyMatrixSubmoduleIff5
import Proofs.Matrix.MatrixDetFinrank25
import Proofs.Matrix.MatrixSubmoduleRingHomEq10
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq37
import Proofs.Polynomial.PolyMatrixDet96
import Proofs.Polynomial.PolyMatrixDetEq57
import Proofs.Padic.PadicPolyMatrixLe2
import Proofs.Padic.PadicMvpolyPoly
import Proofs.MvPolynomial.MvpolyPolyMatrixIff7
import Proofs.Padic.PadicMatrixDet11
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace107
import Proofs.Padic.PadicMatrixSubmodule3

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_2639.AuxNs366
open aux_sym_3065
theorem aux_sym_7065 (_ : F.aux_sym_3085) (_ : F.aux_sym_3740) (_ : F.AuxNs5713) (_ : F.aux_sym_11004) (_ : auxDef_12687) (_ : auxDef_1901) (_ : aux_sym_2902.aux_sym_5618) (p : AuxNs2424.auxDef_6416) (d : aux_sym_9078.aux_sym_6091.auxDef_2625) (r : aux_sym_9078.aux_sym_6091.auxDef_3853)
    {S : aux_sym_10109} (x : Ext S) (_ : primeDef_49 S) (_ : finrankSubmoduleLinearMapDef_2) : aux_sym_6736 S ∧ auxDef_4043 S := by
  have := x.ar.2.2.1
  have := aux_lem_23824; have := B.aux_sym_10565; have := B.aux_sym_7536; have := aux_lem_21571; have := aux_lem_11857; have := aux_lem_29410; have := aux_lem_22687
  have := aux_lem_22806; have := aux_lem_2992; have := aux_lem_31156; have := A.aux_lem_14541; have := A.aux_sym_2297; have := A.aux_sym_7138; have := A.aux_lem_17511; have := aux_sym_10729.aux_sym_3681
  have := aux_sym_10729.aux_lem_25891; have := aux_sym_1633.aux_decl_579; have := aux_sym_1633.aux_sym_4724; have := aux_lem_10590; have := aux_sym_6929.aux_sym_1633.aux_sym_1194; have := aux_sym_6929.aux_sym_1633.aux_sym_6495; have := E.aux_decl_209; have := aux_lem_24869
  have c : E.aux_sym_8136 → auxDef_1838 := fun c => aux_lem_29450 c p d r
  have : E.aux_sym_8136 → primeComplexDef_5 := fun h => aux_sym_6157.aux_lem_4750 aux_lem_31156 (c h) aux_lem_23824 B.aux_sym_10565
  have : mvpolyMatrixRingHomDef_6 := by apply aux_lem_16303 <;> with_reducible assumption
  have : auxDef_11148 := by apply aux_decl_692 <;> with_reducible assumption
  have : aux_sym_8992 := by apply aux_decl_589 <;> with_reducible assumption
  have : complexDef_482 := by apply aux_sym_10729.aux_sym_3817 <;> with_reducible assumption
  have : aux_sym_9778 := by apply AuxNs1277.aux_sym_323 <;> with_reducible assumption
  have : aux_sym_3065.auxDef_11408 := by apply aux_sym_10729.aux_sym_9828 <;> with_reducible assumption
  have : complexDef_296 := by apply aux_sym_10729.aux_lem_959 <;> with_reducible assumption
  have : linearMapComplexDef_21 := by apply aux_sym_10729.aux_lem_5220 <;> with_reducible assumption
  have : auxDef_3040 := by apply aux_sym_10729.aux_sym_3763 <;> with_reducible assumption
  have : auxDef_13874 := by apply aux_sym_2249.aux_lem_885 <;> with_reducible assumption
  have : detNormExpDef := by apply aux_sym_3631.aux_lem_23723 <;> with_reducible assumption
  have : Ext S → primeDef_152 S := by apply B.of_log_lem_25 <;> with_reducible assumption
  have : auxDef_997 S := by apply B.aux_sym_1194 <;> with_reducible assumption
  have : auxDef_3041 S := by apply B.aux_sym_8208 <;> with_reducible assumption
  have : auxDef_1808 S := by apply aux_sym_6115.aux_sym_8784 <;> with_reducible assumption
  have : auxDef_2633 S := by apply aux_sym_3631.aux_sym_1032 <;> with_reducible assumption
  have : auxDef_13633 S := by apply aux_sym_2249.aux_sym_10406 <;> with_reducible assumption
  have : auxDef_329 S := by apply aux_sym_2249.aux_sym_6495 <;> with_reducible assumption
  have : auxDef_12926 S := by apply aux_sym_6115.aux_sym_249 <;> with_reducible assumption
  have : aux_sym_3065.auxDef_5272 S := by apply aux_sym_6115.aux_decl_167 <;> with_reducible assumption
  have : aux_sym_3065.auxDef_6256 S := by apply aux_sym_6115.aux_sym_7065 <;> with_reducible assumption
  apply aux_decl_351 S <;> with_reducible assumption
end aux_sym_6671.aux_sym_2639.AuxNs366
