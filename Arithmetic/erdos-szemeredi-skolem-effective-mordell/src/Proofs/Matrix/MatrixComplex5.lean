module
public import Proofs.Submodule.SubmoduleIdeal
public import Proofs.Submodule.SubmoduleSubalgebra
public import Proofs.Submodule.SubmoduleLinearMapIdealNeZero
public import Proofs.MvPolynomial.MvpolyPolyMatrix43
public import Proofs.MvPolynomial.MvpolyPolyCoeff
public import Proofs.MvPolynomial.MvpolyIdeal
public import Proofs.Submodule.SubmoduleIdealLocalRing3
public import Proofs.Submodule.SubmoduleIdealAlgHomLe
public import Proofs.Submodule.SubmoduleOptionComap
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq23
public import Proofs.MvPolynomial.MvpolyPolySubmodule20
public import Proofs.Polynomial.PolySubmoduleLocalizationMem
public import Proofs.MvPolynomial.MvpolyLocalizationRingHom
public import Proofs.General.AuxLemmas404
public import Proofs.Polynomial.PolySubmoduleLinearMap2
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMap13
public import Proofs.Ideal.IdealAlgHomComap
public import Proofs.Submodule.SubmoduleIdealLocalRing2
public import Proofs.Localization.LocalizationAlgHomSubmonoidMem
public import Proofs.MvPolynomial.MvpolyPolyIdealLe
public import Proofs.Polynomial.PolyIdealFinset
public import Proofs.Finset.FinsetIUnion
public import Proofs.Ideal.IdealMod2
public import Proofs.LinearMap.LinearMapIdealLocalizationEqZero
public import Proofs.MvPolynomial.MvpolyPolyIdeal
public import Proofs.MvPolynomial.MvpolyPolyMatrix66
public import Proofs.Submodule.SubmoduleIdealLocalization3
public import Proofs.Polynomial.PolySubmoduleFinsetEqZero

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs109

theorem aux_lem_26736 : auxDef_6634 :=
  aux_lem_17432 aux_lem_28613
    aux_lem_25463

theorem aux_lem_33142 : idealLocalizationAlgHomDef_6 :=
  aux_lem_6094 aux_lem_24398
    aux_lem_19677

theorem aux_lem_3238 : idealDef_3 :=
  aux_lem_30216 aux_lem_32624
    aux_lem_30711

theorem aux_lem_14002 : submoduleIdealFinsetDef :=
  aux_lem_29569 aux_lem_3238 aux_lem_22312
    aux_lem_3111

theorem aux_lem_9714 : idealLocalizationAlgHomDef_3 :=
  aux_lem_13380 aux_lem_11876 aux_lem_15086

theorem aux_lem_27283 : idealAlgHomDef_7 :=
  aux_lem_22602 aux_lem_29273 aux_lem_1094
    aux_lem_27301 aux_lem_9482

theorem aux_lem_31645 : submoduleSubalgebraDef_2 :=
  aux_lem_22635 aux_lem_13439
    aux_lem_12635

theorem aux_lem_5377 : localizationAlgHomDef_2 :=
  fun D R _ _ _ _ _ => AuxNs5190.localization_alg_hom_ne_zero_lem_2 D R

theorem aux_lem_7681 : algHomDef_208 :=
  fun D _ _ _ _ _ _ _ hg => AuxNs5190.alg_hom_ne_zero_lem_27 (A := D) hg

theorem aux_lem_13263 : algHomListDef :=
  fun D _ _ _ _ _ _ _ h => AuxNs5190.alg_hom_ne_zero_of_list_lem (A := D) h

theorem aux_lem_17892 : idealAlgHomDef_5 :=
  aux_lem_12148 aux_lem_5377 aux_lem_7681 aux_lem_13263
    aux_lem_32069

theorem aux_lem_2843 : idealLocalizationAlgHomDef_4 :=
  aux_lem_19095 aux_lem_17892 aux_lem_9714

theorem aux_lem_26187 : mvpolyPolyIdealDef_21 :=
  aux_lem_26272 aux_lem_26736
    (aux_lem_3425 aux_lem_26736 aux_lem_15092)

theorem of_matrix_complex_lem_130 (g M : ℕ) (ε : Type) [Finite ε] (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (h_step_15634 : ε → ℕ) (hA : matrixComplexDef_198 g M E h_step_15634) : mvpolyPolyMatrixDef_10 g M :=
  of_matrix_complex_lem_34 aux_lem_30777 aux_lem_10722 aux_lem_26187 g M ε
    E h_step_15634 hA

theorem aux_lem_3458 (h : mvpolyPolyCoeffDef_25) : aux_sym_5167.aux_sym_6953.auxDef_6643 :=
  aux_lem_4671 h

end aux_sym_5167.aux_sym_6953.AuxNs109
