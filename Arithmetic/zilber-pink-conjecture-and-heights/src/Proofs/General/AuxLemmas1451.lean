import Proofs.MvPolynomial.MvpolyPolyMatrix235
import Proofs.MvPolynomial.MvpolyPolyMatrixEq102
import Proofs.General.AuxLemmas1589
import Proofs.Matrix.MatrixDetComplexEq8
import Proofs.Matrix.MatrixDetComplex23
import Proofs.Matrix.MatrixDetComplex25
import Proofs.Matrix.MatrixComplexEventuallyEq
import Proofs.Matrix.MatrixLinearMapComplexEq4
import Proofs.Matrix.MatrixSubmonoidComplex3
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq17

set_option autoImplicit false
namespace AuxNs1671.A
open aux_sym_9078.aux_sym_5475
theorem aux_sym_6384 (x : AuxStruct44) : aux_sym_10635 :=
  have aux_sym_725 := aux_lem_5226 aux_lem_19748 aux_lem_6848 aux_lem_4689
  ⟨aux_lem_6848, aux_lem_12646 aux_lem_19748, aux_sym_725, aux_sym_2832.aux_sym_5475.aux_sym_2937.aux_lem_25183 aux_lem_19748 aux_lem_6848 aux_sym_725 (aux_lem_12515 aux_lem_19748 aux_lem_6848 aux_sym_725),
    aux_sym_2832.aux_sym_5475.aux_lem_18670 aux_lem_6848 aux_lem_4689 aux_sym_725 aux_lem_10218, aux_sym_6671.aux_sym_10665.P.aux_lem_7180 x.cone x.ch x.aut x.hc x.aux_sym_6753 x.lv⟩
theorem aux_lem_3887 (a : AuxStruct182) (x : AuxStruct44) : complexOptionDef_7 := aux_sym_2543 a x (aux_sym_6384 x)
theorem aux_lem_6153 (a : AuxStruct182) (x : AuxStruct44) (atlas : aux_sym_2832.aux_sym_5475.auxDef_7488) (en : aux_sym_2832.aux_sym_5475.auxDef_11421) (l1 : finrankDef_40) (aux_sym_2187 : complexEventuallyNhdsDef_6) (aux_sym_3490 : auxDef_4440) : complexDistDef_27 :=
  aux_lem_28795 a x (aux_sym_6384 x) atlas en l1 aux_sym_2187 aux_sym_3490 (aux_lem_3887 a x)
end AuxNs1671.A
