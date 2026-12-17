import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly122
import Proofs.General.AuxLemmas1183
import Proofs.General.AuxLemmas1187
import Proofs.IntermediateField.IntermediateFieldValuationDerivation43
import Proofs.Valuation.ValuationDerivationPolyEq3
import Proofs.Valuation.ValuationPolyCoeffLe
import Proofs.Valuation.ValuationPolyLocalRingLt
import Proofs.IntermediateField.IntermediateFieldValuationDerivation59
import Proofs.Finset.ExpFinsetSumLe4
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler20
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler18
import Proofs.IntermediateField.IntermediateFieldValuationPolyEqZero2
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler19
import Proofs.Computability.Computable73

namespace aux_sym_5167.AuxNs288.AuxNs2543

theorem aux_lem_33288 : numberFieldMvpolyAevalDef_8 :=
  aux_lem_1862 _ (aux_sym_5167.AuxNs2735.aux_lem_32417.2 aux_sym_5167.AuxNs2735.aux_lem_32417.1).2.2

theorem aux_lem_32314 : auxDef_4627 :=
  aux_lem_17879 (aux_sym_5167.V.AuxNs289.aux_lem_29315 aux_sym_5167.V.AuxNs289.aux_sym_10260 aux_sym_5167.V.AuxNs289.aux_lem_27291
    aux_sym_5167.V.AuxNs289.aux_decl_940)

theorem aux_sym_2536 : auxDef_65 :=
  aux_lem_21862 aux_lem_32314
    (AuxNs3019.AuxNs6255.aux_lem_27956 AuxNs3019.AuxNs6255.aux_lem_5960
      AuxNs3019.AuxNs6255.aux_decl_175)
    AuxNs3019.AuxNs6255.aux_decl_175 (AuxNs3019.AuxNs6255.aux_lem_28119 AuxNs3019.AuxNs6255.aux_decl_175)

open aux_sym_5167.AuxNs191.AuxNs380 in
def aux_decl_532 : ℕ → ℕ → ℕ → ℕ :=
  aux_decl_815 (aux_decl_823 aux_decl_1021 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) aux_decl_523)

def aux_decl_479 (A : ℕ → ℕ → ℕ → ℕ) : ℕ := A 2 1 0 + A 3 1 0

theorem aux_eq_lem_6004 (A : ℕ → ℕ → ℕ → ℕ) : aux_decl_479 A = A 2 1 0 + A 3 1 0 := rfl

def termsConstInternal : ℕ := aux_decl_479 aux_decl_532

theorem aux_sym_10853 : AuxNs3655 termsConstInternal :=
  Eq.mpr (congrArg AuxNs3655 (aux_eq_lem_6004 aux_decl_532)) (aux_sym_7226 aux_decl_532 aux_sym_5167.AuxNs191.AuxNs380.aux_lem_27777)

end aux_sym_5167.AuxNs288.AuxNs2543
