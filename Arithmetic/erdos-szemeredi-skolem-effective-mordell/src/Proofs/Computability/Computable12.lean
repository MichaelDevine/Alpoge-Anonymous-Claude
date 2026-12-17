module
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq26
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace19
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe12
public import Proofs.NumberField.NumberFieldFinrankRingHomEq8
public import Proofs.NumberField.NumberFieldMvpolyFinrankNeZero2
public import Proofs.NumberField.NumberFieldPolyFinrankEq
public import Proofs.Derivation.DerivationMvpolyMatrixEq23
public import Proofs.Computability.ComputableList3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq17
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe8
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace25
public import Proofs.NumberField.NumberFieldPlaceMvpolyMem2
public import Proofs.MvPolynomial.MvpolySubmodulePrimeLe4
public import Proofs.MvPolynomial.MvpolyPolyAlgHomEq11
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceMem2
public import Proofs.WittVector.WittMvpolyPoly36
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq11
public import Proofs.Computability.ComputableList2
public import Proofs.MvPolynomial.MvpolyFinsetCoeff3
public import Proofs.NumberField.NumberFieldMvpolyFinrank12
public import Proofs.NumberField.NumberFieldValuationMvpolyLe5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe8
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe13
public import Proofs.MvPolynomial.MvpolyComputableFinsetEq
public import Proofs.NumberField.NumberFieldMvpolyFinrankEq8
public import Proofs.WittVector.WittMvpolyPolyEq2
public import Proofs.WittVector.WittMvpolyPolyEq13
public import Proofs.WittVector.WittIntermediateFieldNumberFieldNeZero2
public import Proofs.WittVector.WittMvpolyPolyEq15
public import Proofs.MvPolynomial.MvpolyPolyMatrix62
public import Proofs.WittVector.WittMvpolyIdeal
public import Proofs.Derivation.DerivationMvpolyMatrix20
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq20
public import Proofs.NumberField.NumberFieldMvpolyFinrank11
public import Proofs.NumberField.NumberFieldMvpolyPolyLe5
public import Proofs.General.AuxLemmas302
public import Proofs.General.AuxLemmas329
public import Proofs.NumberField.NumberFieldMatrixFinrank5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_28388 : computableDef_65 :=
  aux_lem_28117 aux_lem_32373
    (aux_lem_23418 aux_lem_16611 aux_lem_1701
      aux_lem_28634 aux_lem_11983 aux_lem_25051)
    (aux_lem_7236 aux_lem_20940 aux_lem_31241)
    (aux_lem_15497 aux_lem_31241)
    (aux_lem_28012 aux_lem_2455 aux_lem_2133
      aux_lem_25875 aux_lem_11983 aux_lem_25051)
    (aux_lem_9515 aux_lem_20940 aux_lem_31241)
    (aux_lem_18816 aux_lem_31241) aux_lem_7761
    (aux_lem_11705 aux_lem_31241) aux_lem_22973
    aux_lem_17935

theorem aux_lem_6158 : computableDef_186 :=
  aux_lem_23566 (aux_lem_26376 aux_lem_2635)
    aux_lem_25607 (aux_lem_31985 aux_lem_22508)

theorem of_computable_lem_56 (B : ℕ → ℕ) (hB : Computable B) (hC : aux_sym_5167.cardDef_25 B) :
    computableDef_81 :=
  aux_lem_20902
    (aux_lem_3525 B hB hC aux_lem_31322 aux_lem_30707)
    aux_lem_6158

theorem of_computable_lem_10 (B : ℕ → ℕ) (hB : Computable B) (hC : aux_sym_5167.cardDef_25 B) :
    computableDef_68 :=
  aux_lem_7657 (of_computable_lem_56 B hB hC) aux_lem_17708
    aux_lem_11413 aux_lem_13517 aux_lem_16639
    aux_lem_29326 aux_lem_5572 aux_lem_32322
    aux_lem_28388 aux_lem_4852 aux_lem_32373

theorem computable_exists_lem_14 (B : ℕ → ℕ) (hB : Computable B) (hC : aux_sym_5167.cardDef_25 B)
    (hθ : computableDef_105) :
    ∃ (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable M₀ ∧
      Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ auxDef_11753 M₀ C :=
  aux_lem_29725 hθ (of_computable_lem_10 B hB hC) aux_lem_8987
    aux_lem_7963

theorem of_computable_lem_21 (B : ℕ → ℕ) (hB : Computable B) (hC : aux_sym_5167.cardDef_25 B)
    (hθ : computableDef_105) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ : ℕ → ℕ}
    (h_step_52385 : Computable₂ M₁) (h_step_14357 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h_step_34146 : Computable M₂) (h₁ : auxDef_11085 M₁ C₁) (h₂ : auxDef_8392 M₂)
    (hd : matrixComplexDef_21) : computableDef_2 := by
  obtain ⟨h_step_26023, C₈, h_step_25621, h_step_38574, h₈⟩ := computable_exists_lem_14 B hB hC hθ
  exact of_computable_lem_5 h_step_52385 h_step_14357 h_step_34146 h_step_25621 h_step_38574 h₁ h₂ h₈ hd

end aux_sym_5167.aux_sym_6953
