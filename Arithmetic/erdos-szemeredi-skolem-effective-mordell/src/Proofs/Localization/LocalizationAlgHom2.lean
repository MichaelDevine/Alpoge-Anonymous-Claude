module
public import Proofs.MvPolynomial.MvpolyLinIndepIdealDefs
public import Proofs.General.AuxLemmas507
public import Proofs.General.AuxLemmas465
public import Proofs.Measure.MeasureKaehlerMvpolyEq2
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq
public import Proofs.General.AlgHom9
public import Proofs.Localization.LocalizationRingHomAlgHom
public import Proofs.General.AlgHomSubalgebraEq
public import Proofs.MvPolynomial.MvpolyIdealRingHom19
public import Proofs.MvPolynomial.MvpolySubmoduleIdealEq10
public import Proofs.MvPolynomial.MvpolyIdeal4
public import Proofs.MvPolynomial.MvpolyIdealRingHom14
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMap9
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMap18
public import Proofs.Localization.LocalizationAlgHomSubalgebraEq
public import Proofs.Localization.LocalizationRingHomAlgHomMem
public import Proofs.General.AlgHomSubmonoid
public import Proofs.Measure.MeasureDerivationKaehler
public import Proofs.MvPolynomial.MvpolyIdealLocalizationEq
public import Proofs.Submodule.SubmoduleLinearMapLocalizationLe
public import Proofs.Submodule.SubmoduleLinIndepLocalizationMem
public import Proofs.Kaehler.KaehlerLinearMapAlgHom2
public import Proofs.Measure.MeasureMatrixRingHom
public import Proofs.General.AlgHomSubalgebra2
public import Proofs.Derivation.DerivationKaehlerLinearMapEq3
public import Proofs.Derivation.DerivationKaehlerMatrixMem
public import Proofs.Submodule.SubmoduleRingHomComap
public import Proofs.Submodule.SubmoduleAlgHom
public import Proofs.Measure.MeasureMvpolyIdeal2
public import Proofs.Localization.LocalizationAlgHomSubalgebra
public import Proofs.Submodule.SubmoduleIdealLocalization
public import Proofs.Submodule.SubmoduleLinearMapIdeal2
public import Proofs.Kaehler.KaehlerSubalgebraSum
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMapIff
public import Proofs.Submodule.SubmoduleLinearMapAlgHomEq
public import Proofs.LinearMap.LinearMapSum
public import Proofs.MvPolynomial.MvpolyMatrixDet80
public import Proofs.Finset.RingHomAlgHomSubalgebra
public import Proofs.Derivation.DerivationRingHomAlgHomMem2
public import Proofs.Submodule.SubmoduleLinearMapAlgHomLe
public import Proofs.Matrix.MatrixDetRingHomEq3
public import Proofs.Measure.MeasureMatrixDetEq
public import Proofs.Localization.LocalizationRingHomAlgHomEq
public import Proofs.Derivation.DerivationMatrixLocalizationEq
public import Proofs.Matrix.MatrixSubmoduleLinearMapLe2

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open AuxNs60

theorem aux_sym_7396 : auxDef_5440 := aux_lem_18660 aux_lem_22375

theorem aux_lem_8393 : auxDef_11149 :=
  aux_lem_13186 aux_lem_14223 aux_sym_7396 aux_lem_8469
    aux_lem_17745 aux_lem_32773 aux_lem_13518 aux_lem_18650
    aux_lem_6813

theorem aux_lem_21912 : ringHomAlgHomDef_60 :=
  aux_lem_767 aux_lem_31989 aux_lem_25798 aux_lem_8822
    (aux_lem_27679 aux_lem_32053 aux_lem_19910 aux_lem_20780)
    aux_lem_22565 aux_lem_17089 aux_lem_28482 aux_lem_14779

theorem aux_lem_5414 : algHomDef_43 :=
  aux_lem_12802 aux_lem_21594

theorem aux_lem_5319 : localizationAlgHomDef_3 :=
  aux_lem_10228 aux_lem_14223 aux_lem_8393
    (aux_lem_14178 aux_lem_14223 aux_sym_7396) aux_lem_21912
    (aux_lem_2300 aux_lem_31925 aux_lem_3855 aux_lem_24081
      aux_lem_23230)
    aux_lem_24889 (aux_lem_10569 aux_lem_5414)

theorem aux_lem_18953 : aux_sym_5167.aux_sym_6953.ringHomDef_5 :=
  aux_lem_26253 aux_lem_14223 aux_lem_5319
    (aux_lem_2861 aux_lem_21594 aux_lem_31252 aux_lem_31925)
    (aux_lem_4728 aux_lem_21594)
    (aux_lem_22054 aux_lem_21594) aux_lem_10689
    (aux_lem_32858 aux_lem_19521 aux_lem_31252)
    (aux_lem_4854 aux_lem_19521) (aux_lem_18457 aux_lem_14223)
    (aux_lem_20113 (aux_lem_18457 aux_lem_14223))
    (aux_lem_23730 aux_lem_21594)
    (aux_lem_5209 aux_lem_5414 aux_lem_8822)
    (aux_lem_31232 aux_lem_13225 aux_lem_20504 aux_lem_31925) aux_lem_19521

theorem aux_decl_905 : auxDef_4854 := aux_lem_11382 AuxNs41.aux_lem_16193

theorem localization_exists_lem (k : Type) [Field k] :
    ∃ (F : AuxNs4083 ℤ (RatFunc ℚ) 0) (ρ : F.AuxNs353 k),
      Nonempty (AuxNs6725 ρ 1 (FractionRing ρ.Red)) := by
  obtain ⟨F, i, E, h, hρ⟩ := aux_decl_905
  obtain ⟨ρ⟩ := hρ k
  exact ⟨F, ρ, aux_lem_5319 _ _ _ F k ρ i E 1 _ (AlgHom.id _ _) Function.injective_id
    (h ▸ dvd_rfl) (by simp)⟩

end aux_sym_5167.aux_sym_6953.AuxNs1443
