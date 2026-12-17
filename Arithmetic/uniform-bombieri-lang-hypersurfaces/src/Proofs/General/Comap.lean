import Proofs.NumberField.NumberFieldMod23
import Proofs.General.ComapDefs
import Proofs.MvPolynomial.MvpolyPolyLocalRing
import Proofs.NumberField.NumberFieldMvpolyLocalRingMem
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly55
import Proofs.Scheme.SchemeSheafValuationNeZero
import Proofs.Scheme.SchemeSheafSubmoduleMem
import Proofs.Sheaf.SheafNumberFieldNormLe
import Proofs.Valuation.ValuationDerivationMatrixEq6
import Proofs.NumberField.NumberFieldMatrixNorm
import Proofs.NumberField.NumberFieldFinrankNorm5
import Proofs.NumberField.NumberFieldFinrankLog26
import Proofs.Sheaf.SheafAlgHomNorm
import Proofs.Sheaf.SheafNumberFieldSubmoduleLe
import Proofs.Scheme.SchemeSheafDerivationEq4
import Proofs.Scheme.SchemeSheafNumberFieldMem
import Proofs.General.AuxLemmas798
import Proofs.NumberField.NumberFieldMvpoly7

namespace aux_sym_5167.AuxNs416.AuxNs4368
open aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168

theorem aux_lem_29992 : ComapStruct2 where
  fld_2990 := aux_lem_19335
  comap := aux_lem_8197
  base := aux_lem_2553
  aux_sym_10751 := aux_lem_12964
  fld_173 := aux_lem_3532
  generators := aux_lem_28742
  aux_sym_1692 := aux_lem_10340
  aux_sym_7556 := aux_lem_4013
  fld_828 := aux_lem_5709
  aux_sym_4679 := aux_lem_6904
  fld_453 := aux_lem_1712
  aux_sym_1882 := aux_lem_5144

theorem aux_decl_435 : AuxNs3439 :=
  aux_lem_1697 aux_sym_6007 AuxNs1280.aux_sym_6007 AuxNs2660.aux_sym_7389 aux_decl_72 aux_lem_29992 aux_sym_7928 aux_sym_4663

theorem aux_lem_16107 : sheafNumberFieldFinrankDef_6 := (aux_lem_1071 aux_sym_6007 aux_decl_72 aux_lem_29992 AuxNs416.aux_decl_435 aux_decl_435).1

theorem aux_lem_21177 : sheafNumberFieldFinrankDef_7 :=
  (aux_lem_1071 aux_sym_6007 aux_decl_72 aux_lem_29992 AuxNs416.aux_decl_435 aux_decl_435).2.1

theorem aux_lem_781 : sheafNumberFieldFinrankDef_4 := (aux_lem_1071 aux_sym_6007 aux_decl_72 aux_lem_29992 AuxNs416.aux_decl_435 aux_decl_435).2.2

theorem aux_le_lem_10117 (g : ℕ) : auxDef_13708 g ≤ ack 17 (g + 5) := AuxNs1280.aux_le_lem_2202 3 g

theorem aux_lem_15391 : AuxNs6167 := aux_lem_4095 aux_decl_72.aux_sym_7738 aux_sym_2898 aux_sym_4466 aux_lem_28742

theorem aux_lem_24636 : sheafNumberFieldDef_4 :=
  aux_lem_2097 aux_lem_6303 aux_lem_27457 aux_decl_72.aux_sym_9165 aux_decl_72.rank
    (aux_decl_72.fld_2410 (aux_decl_72.localFrame aux_decl_72.fld_363 aux_decl_72.fld_2285 aux_decl_72.fld_1592
      aux_decl_72.fld_1743 aux_decl_72.fld_313) aux_decl_72.fld_2315 (aux_decl_72.fld_770 aux_decl_72.aux_sym_8086)
      aux_decl_72.parameters aux_decl_72.rank aux_sym_6007.wedge)

theorem aux_lem_33186 : sheafNumberFieldAlgHomDef :=
  aux_lem_28367 aux_decl_72.fld_2315 aux_decl_72.parameters aux_decl_72.aux_sym_9165
    (aux_decl_72.fld_770 aux_decl_72.aux_sym_8086) aux_sym_6007.wedge aux_decl_72.fld_313 aux_decl_72.rank aux_lem_28742

end aux_sym_5167.AuxNs416.AuxNs4368
