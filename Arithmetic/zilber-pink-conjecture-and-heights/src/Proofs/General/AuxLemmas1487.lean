import Proofs.General.AuxLemmas1539
import Proofs.MvPolynomial.MvpolyMatrixSubgroup24
import Proofs.Matrix.MatrixTraceSubmoduleMem5
import Proofs.Matrix.MatrixRingHomSubgroup3
import Proofs.Matrix.MatrixDetSubmoduleEq27
import Proofs.General.AuxLemmas1490
import Proofs.Matrix.MatrixDetTrace61
import Proofs.Matrix.MatrixSubmoduleRingHomLe
import Proofs.Matrix.MatrixFinrankSubmodule16
import Proofs.MvPolynomial.MvpolyMatrixDetLe42
import Proofs.Matrix.MatrixDetComplex63
import Proofs.MvPolynomial.MvpolyPolyMatrixIff10
import Proofs.General.AuxLemmas1519
import Proofs.MvPolynomial.MvpolySubgroupComplex9
import Proofs.Finset.SubgroupFinsetCard2
import Proofs.Polynomial.PolyMatrixDetEqZero4
import Proofs.General.AuxLemmas1606
import Proofs.General.AuxLemmas1478

set_option autoImplicit false
namespace aux_sym_4729.B
open aux_sym_3620 aux_sym_3620.aux_sym_8946 AuxNs4663 aux_sym_2281.aux_sym_214

theorem aux_sym_3750 : auxDef_2501 :=
  have b := U.AuxNs4059.aux_sym_7739 (aux_lem_4039 ⟨⟩)
  have g := U.aux_sym_8992.aux_lem_28218 aux_decl_371 b
  have l := U.AuxNs4880.aux_decl_157 aux_decl_371 (aux_lem_17592 ⟨⟩) (aux_lem_29055 ⟨⟩) (aux_lem_1524 ⟨⟩) (aux_lem_32220 ⟨⟩) U.AuxNs2474.aux_sym_8590
  have c := U.AuxNs4361.aux_lem_14664 (aux_lem_23700 ⟨⟩) (aux_lem_30160 ⟨⟩) (aux_lem_29956 ⟨⟩) (aux_lem_21486 ⟨⟩)
  U.aux_sym_3750 (U.aux_sym_4376.aux_lem_15213 aux_decl_371 (aux_lem_4379 ⟨⟩) b (U.AuxStruct134.aux_lem_30840 (aux_lem_28979 ⟨⟩) (aux_lem_31574 ⟨⟩) (aux_lem_27959 ⟨⟩) (aux_lem_9904 ⟨⟩) b)
      (U.MvpolyMatrixNs33.aux_lem_12508 aux_decl_371 (aux_lem_28979 ⟨⟩) (aux_lem_4379 ⟨⟩) b) g c) l (U.AuxNs3165.aux_sym_4935 aux_decl_371 b g U.aux_sym_5566.aux_sym_8744 U.AuxNs2474.aux_sym_8590)
    (U.AuxNs5791.aux_decl_157 aux_decl_371 (aux_lem_17592 ⟨⟩) (aux_lem_29055 ⟨⟩) (aux_lem_1524 ⟨⟩) (aux_lem_32220 ⟨⟩) U.aux_sym_5566.aux_sym_8744 U.AuxNs2474.aux_sym_8590 l) (U.AuxNs6788.aux_sym_8235 aux_sym_3620.J.aux_sym_6055 aux_decl_371)
    (U.aux_lem_32303 aux_decl_371 aux_sym_3620.J.aux_sym_6055 aux_lem_2971 aux_sym_9078.aux_lem_31111 aux_sym_1062 aux_lem_8177 aux_sym_5108.aux_sym_4293 (aux_sym_9078.aux_sym_7320.aux_lem_21747 aux_sym_3620.J.aux_lem_28558 aux_lem_7167)
      (aux_sym_5108.eqn (aux_lem_27176 ⟨⟩) aux_sym_5108.cut) aux_sym_3620.J.aux_sym_1982 (aux_sym_9078.aux_sym_7320.aux_lem_30713 aux_sym_3620.J.aux_lem_28558)) c aux_lem_2971 aux_sym_1062 aux_lem_8177
theorem aux_lem_26422 (aux_sym_9853 : subgroupDef_37) : auxDef_13616 := aux_lem_1664 J.aux_lem_24715 J.aux_lem_24004 (AuxNs6209.aux_sym_1793 (aux_lem_18369 ⟨⟩) (aux_lem_7713 ⟨⟩) (aux_lem_13765 ⟨⟩) (aux_lem_29956 ⟨⟩)
  (aux_lem_28573 ⟨⟩) J.aux_lem_24715 J.aux_lem_5194 J.aux_lem_29894 J.aux_lem_25444 J.aux_lem_25270 J.aux_lem_14610 J.aux_lem_16239 J.aux_lem_20745 J.aux_lem_24004
  J.aux_lem_20886 J.aux_lem_27751) aux_sym_9853

theorem aux_lem_33528 (alg : aux_decl_490) (h_step_35342 : auxDef_13355) (aux_sym_9853 : subgroupDef_37) : subgroupDef_32 :=
  have s := AuxNs3076.aux_sym_5615 AuxNs3076.aux_sym_378
  have d := AuxNs4604.den (aux_lem_31696 ⟨⟩) (aux_lem_28979 ⟨⟩) (aux_lem_9904 ⟨⟩) (aux_sym_9078.aux_sym_7320.aux_lem_1362 (aux_lem_28737 ⟨⟩) aux_sym_9078.aux_lem_31111)
  have i := aux_sym_3798 J.aux_lem_24715 J.aux_lem_28796 J.aux_lem_16239
  aux_sym_4729.B.top aux_sym_8060 aux_sym_1139 s (aux_lem_81 aux_sym_1139 AuxNs3076.aux_sym_378 s) (aux_sym_680 AuxNs3076.aux_sym_378) d (AuxNs4604.aux_decl_321 (aux_lem_31696 ⟨⟩) (aux_lem_4039 ⟨⟩) (aux_lem_5569 ⟨⟩) (aux_lem_28979 ⟨⟩) (aux_lem_28737 ⟨⟩)
      (aux_lem_9904 ⟨⟩) (aux_lem_12675 ⟨⟩) aux_sym_8060 aux_sym_1139 AuxNs3076.aux_sym_378 d aux_sym_9078.aux_lem_31111) (AuxNs1202.aux_sym_407 aux_sym_9078.aux_lem_20946 aux_sym_9078.aux_lem_13601)
    (aux_sym_6671.aux_sym_10278.R.aux_sym_7605 J.aux_lem_27885 aux_sym_6671.aux_sym_10278.aux_lem_7671) aux_sym_6671.aux_sym_10278.T.aux_lem_19164 (aux_sym_9767 J.aux_lem_24715 i)
    (aux_sym_3797 J.aux_lem_24715 J.aux_lem_28796 aux_sym_8060 (aux_sym_2281.AuxNs3645.aux_sym_7649 aux_sym_8060 aux_sym_1139) i)
    (AuxNs3252.aux_lem_5376 (aux_lem_31696 ⟨⟩) (aux_lem_4039 ⟨⟩) (aux_lem_5569 ⟨⟩) (aux_lem_28737 ⟨⟩) (aux_lem_12675 ⟨⟩) aux_sym_10360.aux_lem_21743 C.aux_lem_11067)
    (h_step_35342 (alg J.aux_lem_16970)) aux_sym_3750 (AuxNs1994.aux_sym_8235 aux_decl_371 (aux_lem_4379 ⟨⟩)) (AuxNs1994.aux_sym_7180 aux_decl_371 (aux_lem_31696 ⟨⟩) (aux_lem_28979 ⟨⟩) (aux_lem_8876 ⟨⟩) J.aux_lem_24715 aux_sym_8060
      (aux_sym_2281.MatrixSubmoduleNs13.aux_sym_2028 (aux_lem_31696 ⟨⟩) (aux_lem_5569 ⟨⟩) (aux_lem_28979 ⟨⟩) (aux_lem_9904 ⟨⟩) aux_sym_8060)) (aux_lem_26422 aux_sym_9853) aux_lem_2971 aux_sym_9078.aux_lem_31111

end aux_sym_4729.B
