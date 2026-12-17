import Proofs.General.AuxLemmas346
import Proofs.MvPolynomial.MvpolySubgroupFinsetMem
import Proofs.General.AuxLeLemmas208
import Proofs.Matrix.MatrixDetSubmodule40
import Proofs.Matrix.MatrixFinrankSubmodule30
import Proofs.MvPolynomial.MvpolyMatrixFinrank25
import Proofs.General.AuxLemmas1603
import Proofs.MvPolynomial.MvpolyIdealComplex3
import Proofs.MvPolynomial.MvpolyMatrixFinrankEq9
import Proofs.MvPolynomial.MvpolyPolyFinrank24
import Proofs.Matrix.MatrixComplexFinset14
import Proofs.Matrix.MatrixSubgroupFinsetEq2
import Proofs.MvPolynomial.MvpolyPolySubmoduleMem6
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq23
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff9
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix64

set_option autoImplicit false
namespace aux_sym_3620.aux_sym_8946
open aux_sym_9078 AuxNs4663

theorem aux_lem_25141 : X.subgroupDef_13 := X.aux_lem_17326 aux_decl_371 aux_lem_2971 aux_sym_3620.aux_lem_483

theorem aux_sym_1062 : auxDef_11985 :=
  have c := P.aux_sym_1193 J.aux_sym_7527
  aux_sym_5108.aux_sym_1062 J.aux_sym_7527 aux_sym_5108.aux_sym_3890 (aux_sym_5108.aux_sym_1508 J.aux_sym_7527 c aux_sym_5108.aux_sym_3890 (P.aux_lem_32560 J.aux_sym_7527 c P.aux_sym_8610 aux_sym_5108.aux_sym_3890)) (aux_sym_5108.aux_sym_6176 J.aux_sym_7527 c aux_sym_5108.aux_sym_3890)

theorem aux_lem_11902 : auxDef_3690 :=
  have b := U.AuxNs4059.aux_sym_7739 (aux_lem_4039 ⟨⟩)
  have g := U.aux_sym_8992.aux_lem_28218 aux_decl_371 b
  have l := U.AuxNs4880.aux_decl_157 aux_decl_371 (aux_lem_17592 ⟨⟩) (aux_lem_29055 ⟨⟩) (aux_lem_1524 ⟨⟩) (aux_lem_32220 ⟨⟩) U.AuxNs2474.aux_sym_8590
  U.top
    (U.aux_sym_4376.aux_lem_15213 aux_decl_371 (aux_lem_4379 ⟨⟩) b (U.AuxStruct134.aux_lem_30840 (aux_lem_28979 ⟨⟩) (aux_lem_31574 ⟨⟩) (aux_lem_27959 ⟨⟩) (aux_lem_9904 ⟨⟩) b)
      (U.MvpolyMatrixNs33.aux_lem_12508 aux_decl_371 (aux_lem_28979 ⟨⟩) (aux_lem_4379 ⟨⟩) b) g
      (U.AuxNs4361.aux_lem_14664 (aux_lem_23700 ⟨⟩) (aux_lem_30160 ⟨⟩) (aux_lem_29956 ⟨⟩) (aux_lem_21486 ⟨⟩)))
    l (U.AuxNs3165.aux_sym_4935 aux_decl_371 b g U.aux_sym_5566.aux_sym_8744 U.AuxNs2474.aux_sym_8590)
    (U.AuxNs5791.aux_decl_157 aux_decl_371 (aux_lem_17592 ⟨⟩) (aux_lem_29055 ⟨⟩) (aux_lem_1524 ⟨⟩) (aux_lem_32220 ⟨⟩) U.aux_sym_5566.aux_sym_8744 U.AuxNs2474.aux_sym_8590 l) (U.AuxNs6788.aux_sym_8235 J.aux_sym_6055 aux_decl_371)
    (U.aux_lem_32303 aux_decl_371 J.aux_sym_6055 aux_lem_2971 aux_lem_31111 aux_sym_1062 aux_lem_8177 aux_sym_5108.aux_sym_4293 (aux_sym_7320.aux_lem_21747 J.aux_lem_28558 aux_lem_7167)
      (aux_sym_5108.eqn (aux_lem_27176 ⟨⟩) aux_sym_5108.cut) J.aux_sym_1982 (aux_sym_7320.aux_lem_30713 J.aux_lem_28558))

end aux_sym_3620.aux_sym_8946
