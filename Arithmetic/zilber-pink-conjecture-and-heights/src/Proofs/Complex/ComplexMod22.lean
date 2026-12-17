import Proofs.MvPolynomial.MvpolyMatrixSubmoduleMem5
import Proofs.IntermediateField.IntermediateFieldMvpolyComplexIff
import Proofs.MvPolynomial.MvpolyComplexExists
import Proofs.Matrix.MatrixSubmoduleComplex21
import Proofs.Matrix.MatrixSubmoduleLinearMapNeZero2

set_option autoImplicit false
namespace aux_sym_4729.Q
open aux_sym_6671 aux_sym_4729.J aux_sym_4729.K

theorem aux_lem_5511 (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (sp : aux_sym_2902.auxDef_11408) (fr : AuxStruct23.auxDef_9268) (ho : AuxStruct23.complexContinuousNormDef_2) (ch : AuxStruct23.auxDef_11976) (nu : AuxStruct23.AuxNs1720) (aux_sym_6886 : AuxStruct23.auxDef_11677)
    (aux_sym_4243 : AuxStruct23.auxDef_12162) (aux_sym_10622 : auxDef_4396) (aux_sym_1793 : B.aux_sym_7322) (n1 : aux_sym_9078.F.aux_sym_10678) (aux_sym_10448 : aux_sym_4729.F.schemeIntermediateFieldDef) (fa : aux_sym_4729.F.auxDef_9597) (F : ℕ → ℕ) (g : aux_decl_957 F)
    (re : auxDef_12687 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 F)))) (ok : AuxStruct123 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 F))))) : AuxNs237 :=
  have g1 := aux_lem_10807 g.toAuxStruct114
  have g2 := aux_lem_10807 g1
  have aux_sym_8244 : aux_decl_957 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 F))) := ⟨aux_lem_10807 g2, fun R => (g.aux_sym_1305 R).trans ((aux_le_lem_7285 g.toAuxStruct114 R).trans ((aux_le_lem_7285 g1 R).trans (aux_le_lem_7285 g2 R)))⟩
  aux_sym_4729.F.aux_sym_1183.aux_lem_1839 aux_sym_10448 fa (aux_sym_158 lv aux_sym_4243 aux_sym_1793 n1) _ ok (aux_sym_4729.F.of_complex_lem_294 lv fr ho ch nu aux_sym_6886 AuxNs366.aux_sym_1298 AuxNs366.aux_sym_4696 (AuxNs366.aux_sym_5331 ℂ) AuxNs366.aux_sym_407 _ aux_sym_8244)
    (aux_sym_2835 lv aux_sym_4243 aux_sym_1793 aux_sym_10622 aux_sym_6886 _ aux_sym_8244 re (aux_sym_4565 aux_sym_10256 sp _ g2 (aux_sym_5021.AuxNs3972.aux_sym_9323 ⟨g1, fun _ => le_rfl⟩)
      (aux_sym_5021.AuxNs1277.aux_lem_26327 (aux_sym_5021.aux_sym_378 g1.le) ⟨g1, fun _ => le_rfl⟩ (aux_sym_5021.AuxNs3972.aux_sym_9323 ⟨g.toAuxStruct114, fun _ => le_rfl⟩))))

end aux_sym_4729.Q
