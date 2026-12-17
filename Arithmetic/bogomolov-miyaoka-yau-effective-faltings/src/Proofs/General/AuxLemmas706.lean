import Proofs.General.AuxLemmas732
import Proofs.MvPolynomial.MvpolyLocalizationOptionExists
import Proofs.MvPolynomial.MvpolyFinsetCoeff20
import Proofs.Valuation.ValuationMvpolyPoly8
import Proofs.MvPolynomial.MvpolyPolyFinsetLt
import Proofs.MvPolynomial.MvpolyIdealLocalRingIff2
import Proofs.MvPolynomial.MvpolyAlgHomCoeffNeZero
import Proofs.IntermediateField.IntermediateFieldValuationDerivation39
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly96
import Proofs.Valuation.ValuationDerivationMvpolyEq4
import Proofs.Derivation.DerivationMvpolyPolyEq22
import Proofs.Derivation.DerivationMvpolyMatrixEq40
import Proofs.MvPolynomial.MvpolyFinsetCard16
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly112
import Proofs.Valuation.ValuationDerivationMvpolyMem3
import Proofs.Valuation.ValuationDerivationMvpolyMem4
import Proofs.NumberField.NumberFieldValuationDerivationEq2
import Proofs.NumberField.NumberFieldMvpolyCardEq
import Proofs.NumberField.NumberFieldPlaceMvpolyEq24
import Proofs.NumberField.NumberFieldExp
import Proofs.NumberField.NumberFieldMvpolyMatrixEqZero6
import Proofs.NumberField.NumberFieldMvpolyNormEq2
import Proofs.MvPolynomial.MvpolyCardAeval
import Proofs.NumberField.NumberFieldMvpolyMatrixEq23
import Proofs.NumberField.NumberFieldMvpolyFinrankEq12
import Proofs.NumberField.NumberFieldDerivationMvpoly35
import Proofs.NumberField.NumberFieldMvpolyFinrank90
import Proofs.NumberField.NumberFieldValuationDerivationNeZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation41

namespace aux_sym_5167.aux_sym_6159
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

theorem aux_sym_7389 : AuxNs5867 :=
  ⟨aux_lem_27646, aux_lem_20526, aux_lem_12359, AuxNs1778, aux_lem_23845,
    aux_lem_26239, aux_lem_29357, aux_lem_13388, aux_lem_14064, aux_lem_30498,
    aux_lem_17759, aux_lem_20137, aux_lem_22546, aux_lem_22703, aux_lem_6192,
    aux_lem_23689, aux_lem_25825, aux_lem_9219, aux_lem_11395, aux_lem_13240,
    aux_lem_7833, aux_lem_7991, aux_lem_30217, aux_lem_19930, aux_lem_17032,
    aux_lem_32363, aux_lem_1554⟩

theorem aux_decl_435 : AuxNs3439 := aux_lem_17370 aux_sym_7389

theorem aux_lem_968 : auxDef_5776 fun g => ack 17 (g + 5) := by
  intro g P T m k N f p q hf hd hp hq F _ _ y hy
  refine (aux_decl_435.1.2.1 g P T m k N f p q hf hd hp hq F y hy).imp
    (AuxNs890.aux_sym_7242.aux_lem_7501 (aux_le_lem_10117 g)) fun h => h.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_le_lem_10117 _))
    (add_nonneg zero_le_one (AuxNs890.aux_sym_7242.log_le_lem_384 F))

theorem langVojtaWith : auxDef_13057 fun g => ack 17 (g + 5) := by
  intro g P T m f hf hd hi F _ _ y hy
  refine (aux_decl_435.1.2.2.1 g P T m f hf hd hi F y hy).imp
    (AuxNs890.aux_sym_7242.aux_lem_7501 (aux_le_lem_10117 g)) fun h => h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_le_lem_10117 _)) (AuxNs890.AuxNs552.le_of_number_field_lem_43 P y)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_le_lem_10117 _))
      (add_nonneg zero_le_one (AuxNs890.aux_sym_7242.log_le_lem_384 F))

theorem bombieriLangWith_ack : aux_sym_956.auxDef_7548 fun g => ack 17 (g + 5) := by
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_step_34892 F _ _ _ x hx hxb
  refine (aux_decl_435.1.2.2.2 g k θ V b hb n m T f hθ hg ht hw hf h_step_34892 F x hx hxb).imp
    (AuxNs890.aux_sym_7242.aux_lem_7501 (aux_le_lem_10117 g)) fun h => h.trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_le_lem_10117 _))
    (add_nonneg zero_le_one (AuxNs890.aux_sym_7242.log_le_lem_384 F))

theorem aux_sym_6875 : aux_sym_956.auxDef_8873 := aux_sym_956.aux_lem_23772 _ bombieriLangWith_ack

end aux_sym_5167.aux_sym_6159
