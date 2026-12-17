import Proofs.General.AuxDefs51
import Proofs.NumberField.NumberFieldLog12
import Proofs.MvPolynomial.MvpolyMatrixDetEq58
import Proofs.Polynomial.PolyPowerSeriesCoeff5
import Proofs.MvPolynomial.MvpolyPolyMatrix140
import Proofs.MvPolynomial.MvpolyPolyLinearMap8
import Proofs.NumberField.NumberFieldPlaceMvpolyLe70
import Proofs.Derivation.DerivationMvpolyPoly57
import Proofs.MvPolynomial.MvpolyPolyMatrix139
import Proofs.NumberField.NumberFieldMvpolyMatrixLe42
import Proofs.MvPolynomial.MvpolyMatrixDetEq57

namespace aux_sym_4781.aux_sym_9190.AuxNs423
open aux_sym_9190.AuxNs4048 aux_sym_9190.AuxNs896

theorem aux_lem_17809 : AuxStruct254 where
  integer := aux_lem_15936
  aux_sym_2624 := aux_lem_1873
  simple := aux_lem_15613
  aux_sym_10313 := aux_lem_11689
  relation := aux_lem_26794
  height := aux_lem_31077
  mono := aux_lem_15789
  aux_sym_5318 := aux_lem_28302
  aux_sym_2690 := aux_lem_25718
  step := aux_decl_945
  aux_sym_7831 := aux_lem_4351
  bound := aux_lem_25482

theorem aux_lem_31563 (aux_sym_8186 : auxDef_8382) (gate : ∀ a, mvpolyCardSumDef a (aux_sym_217 a 8))
    (symbols : AuxNs276)
    (aux_sym_7831 : aux_sym_8528.AuxNs3049 aux_sym_8528.AuxNs3049.auxDef_12750) (zero :
        aux_sym_8528.numberFieldFinrankLogDef_69 aux_sym_8528.auxDef_3428) :
    (∀ d n : ℕ, aux_sym_4157.SharpInequalityAtInternal d (1 / (n + 1)) (AuxNs4048.aux_decl_858 d n)) ∧ aux_sym_4157.auxDef_1039 :=
  aux_lem_13400 aux_lem_17809 aux_sym_8186 gate symbols aux_sym_7831 zero aux_sym_8528.aux_lem_31361

end aux_sym_4781.aux_sym_9190.AuxNs423
