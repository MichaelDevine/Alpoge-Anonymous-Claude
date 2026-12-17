import Proofs.General.AuxLemmas1465
import Proofs.Complex.ComplexMod22
import Proofs.General.AuxLemmas1519
import Proofs.Polynomial.PolyMatrixDet67
import Proofs.MvPolynomial.MvpolyIdealRingHom38
import Proofs.Complex.SubgroupComplexFinset5
import Proofs.IntermediateField.IntermediateFieldMvpolySubmodule28
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe10

set_option autoImplicit false
namespace aux_sym_4729.AuxNs6148
open AuxNs3604 aux_sym_4729.F.AuxNs366 aux_sym_4729.J AuxNs6332
variable (o : AuxNs372)
include o
theorem aux_sym_1793 : B.aux_sym_7322 := B.AuxNs6209.aux_sym_1793 (aux_lem_18369 o) (aux_lem_7713 o) (aux_lem_13765 o) (aux_lem_29956 o) (aux_lem_28573 o) (aux_lem_24715 o) (aux_lem_5194 o)
  (aux_lem_29894 o) (aux_lem_25444 o) (aux_lem_25270 o) (aux_lem_14610 o) (aux_lem_16239 o) (aux_lem_20745 o) (aux_lem_24004 o) (aux_lem_20886 o) (aux_lem_27751 o)
theorem aux_sym_10648 : B.subgroupDef_37 := B.aux_sym_7106.aux_sym_9853 (aux_lem_24715 o) (aux_lem_28796 o)
theorem aux_sym_2835 (F : ℕ → ℕ) (g : aux_decl_957 F) (re : auxDef_12687 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 F)))) : Q.auxDef_8563 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 F)))) :=
  have g1 := aux_lem_10807 g.toAuxStruct114
  have g2 := aux_lem_10807 g1
  Q.aux_sym_2835 (aux_lem_24715 o) (aux_lem_24004 o) (aux_sym_1793 o) (aux_lem_25270 o) (aux_lem_20745 o) _
    ⟨aux_lem_10807 g2, fun R => (g.aux_sym_1305 R).trans ((aux_le_lem_7285 g.toAuxStruct114 R).trans ((aux_le_lem_7285 g1 R).trans (aux_le_lem_7285 g2 R)))⟩ re
    (Q.aux_sym_4565 (aux_lem_5194 o) (aux_lem_16371 o) _ g2 (aux_sym_5021.AuxNs3972.aux_sym_9323 ⟨g1, fun _ => le_rfl⟩)
      (aux_sym_5021.AuxNs1277.aux_lem_26327 (aux_sym_5021.aux_sym_378 g1.le) ⟨g1, fun _ => le_rfl⟩ (aux_sym_5021.AuxNs3972.aux_sym_9323 ⟨g.toAuxStruct114, fun _ => le_rfl⟩)))
theorem aux_lem_27750 (aux_sym_5190 : auxDef_1590) (F : ℕ → ℕ) (g : aux_decl_957 F) (re : auxDef_12687 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 F)))) (h_step_15910 : auxDef_12687 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 F)))))
    (ok : AuxStruct123 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 F))))) : AuxNs896 := AuxNs2935.top (aux_sym_251 o)
  (aux_sym_4729.F.aux_sym_7637 (aux_decl_371 o) (aux_lem_24715 o) (aux_lem_29894 o) (aux_lem_25270 o) (aux_lem_14610 o) (aux_lem_16239 o) (aux_lem_20745 o) (aux_lem_24004 o)
    (aux_sym_6671.aux_sym_8411.M.aux_lem_26621 (aux_lem_5194 o) (aux_lem_7468 o) (aux_lem_27947 o) (aux_lem_25444 o) (aux_decl_148 o) (aux_decl_177 o)))
  (AuxNs5707.aux_decl_130 (aux_lem_24715 o) (aux_lem_28796 o) (aux_lem_16239 o) (aux_lem_3175 o) (aux_lem_6879 o) (aux_lem_20745 o))
  (aux_sym_10287.aux_sym_8430 (aux_lem_27324 o) (AuxNs2739.aux_sym_742 (aux_lem_20021 o) (aux_lem_16401 o) (aux_lem_24715 o)) AuxNs2739.aux_lem_10531 AuxNs4493.aux_sym_7911 AuxNs4493.aux_sym_6944 AuxNs755.aux_sym_7632 AuxNs755.aux_sym_4091) AuxNs2388.aux_sym_8472
  (AuxNs674.aux_sym_1110 (aux_lem_23234 o) (aux_lem_24715 o) (aux_lem_28796 o) (aux_lem_16239 o) (aux_lem_20745 o) IntermediateFieldMvpolyNs30.aux_sym_5033 (aux_sym_8725.aux_lem_18921 IntermediateFieldMvpolyNs30.aux_sym_5033)) aux_sym_5190
  (AuxNs2388.aux_lem_25504 K.AuxNs366.aux_lem_10622 K.AuxNs366.aux_sym_407 K.AuxNs366.aux_sym_4696 K.AuxNs366.aux_sym_1298) (AuxNs2388.aux_sym_158 (aux_lem_24715 o) (aux_lem_24004 o) (aux_sym_1793 o) (aux_sym_10648 o) (aux_lem_18369 o)) _ ok h_step_15910 (aux_sym_2835 o F g re)
end aux_sym_4729.AuxNs6148
