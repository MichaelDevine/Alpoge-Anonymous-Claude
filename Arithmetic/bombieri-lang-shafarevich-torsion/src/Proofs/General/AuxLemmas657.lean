import Proofs.General.AuxDefs15
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq13
import Proofs.MvPolynomial.MvpolyFinrankSubmodule12
import Proofs.MvPolynomial.MvpolyPolySubmodule5
import Proofs.MvPolynomial.MvpolyMatrixDetExists2
import Proofs.MvPolynomial.MvpolyLocalizationAlgHomLe
import Proofs.General.AuxLemmas653
import Proofs.MvPolynomial.MvpolyPolyFinrankLe
import Proofs.General.AuxLemmas246
import Proofs.General.AuxLemmas231
import Proofs.NumberField.NumberFieldMvpolyPolyEq2
import Proofs.General.AuxLemmas275
import Proofs.NumberField.NumberFieldMvpolyPolyLe13

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391

theorem aux_lem_18937 : AuxStruct225 where
  linear := aux_sym_5167.AuxNs333.aux_lem_3911
  relation := aux_sym_5167.AuxNs333.aux_decl_865
  zeros := aux_sym_5167.AuxNs333.aux_lem_33523
  rank := aux_sym_5167.AuxNs333.aux_lem_29096
  small := AuxNs333.aux_lem_21730
  transfer := aux_sym_5167.AuxNs333.aux_sym_6893
  degree := aux_lem_6327
  witness := aux_lem_28655
  aux_sym_7596 := aux_lem_12591
  traces := aux_lem_17415
  aux_sym_8886 := aux_lem_12698
  fields := aux_lem_18031

theorem aux_lem_25258 (s : AuxStruct194) (a : ℕ) (lift : AuxNs1934.AuxNs47.intermediateFieldMvpolyAlgHomDef)
    (minpoly : AuxNs32.mvpolyPolyCoeffDef_6) (place : AuxNs5957.intermediateFieldSubalgebraDef_3) (aux_sym_6266 : AuxNs5957.intermediateFieldDerivationDef_9)
    (ext : AuxNs5957.intermediateFieldDerivationDef_13) : AuxNs5910 a (aux_sym_217 a 9) fun g => 2 ^ aux_sym_217 a 9 g :=
  aux_lem_25842 s a aux_lem_18937 lift minpoly place aux_sym_6266 ext

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
