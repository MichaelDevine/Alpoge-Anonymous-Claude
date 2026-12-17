import Proofs.General.AuxLemmas551
import Proofs.Measure.MeasureNumberFieldMvpoly
import Proofs.Measure.MeasureMvpolyPoly8
import Proofs.Kaehler.KaehlerAlgHomSubalgebraEq
import Proofs.General.AuxLtLemmas7
import Proofs.MvPolynomial.MvpolyMatrixRingHom3
import Proofs.General.AuxLemmas387
import Proofs.General.AuxLemmas651
import Proofs.NumberField.NumberFieldMod13
import Proofs.MvPolynomial.MvpolyMatrix4
import Proofs.General.AuxLemmas308
import Proofs.Measure.MeasurableMeasureComplexEqZero
import Proofs.Valuation.ValuationFinset
import Proofs.Measure.MeasureIntermediateFieldMvpoly4
import Proofs.Measure.MeasureIntermediateFieldMvpoly5
import Proofs.Finset.FinsetSumEq2
import Proofs.Measure.MeasureIntermediateFieldDerivationEq
import Proofs.Matrix.MatrixComplexContinuousLe2
import Proofs.Measure.MeasureIntermediateFieldMvpoly6
import Proofs.MvPolynomial.MvpolyMatrixRingHomNeZero
import Proofs.Measure.MeasureMvpolyRingHom3
import Proofs.Measure.MeasureIntegrableIntegralLe11
import Proofs.NumberField.NumberFieldKaehlerLinearMap3
import Proofs.NumberField.NumberFieldKaehlerRingHomNeZero
import Proofs.NumberField.NumberFieldMvpolyPolyMem
import Proofs.IntermediateField.IntermediateFieldNumberFieldIdealInjective
import Proofs.Measure.MeasureIntermediateFieldMvpoly
import Proofs.Measure.MeasureMvpolyPolyMem
import Proofs.NumberField.NumberFieldValuationFilterNe
import Proofs.MvPolynomial.MvpolyMatrixFinrank2
import Proofs.Measure.MeasureMvpolyMatrix21
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq
import Proofs.NumberField.NumberFieldMvpolyMatrix40

namespace aux_sym_5167.aux_sym_6953

open AuxNs4304

theorem aux_lt_lem_1242 : auxDef_13945 ∧
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → numberFieldMvpolyMatrixDef_42 g M hM :=
  aux_lt_lem_947 AuxNs4304.aux_lem_32406.1 aux_lem_4886
    AuxNs4304.aux_lem_32406.2.1 AuxNs6580.aux_lem_25577 AuxNs6580.aux_lem_14818
    AuxNs6580.aux_lem_19046 AuxNs6580.aux_lem_19622
    AuxNs6580.aux_lem_32645 aux_lem_32424
    aux_lem_15230

theorem aux_lem_18856 : auxDef_10957 :=
  aux_lem_26995 aux_lem_10790

theorem aux_lem_9715 : mvpolyMatrixComplexDef_49 := fun g N hN h2 =>
  ⟨AuxNs4304.auxDef_1742 g N, by unfold AuxNs4304.auxDef_1742; positivity,
    fun _ h _ _ => AuxNs4304.complex_eq_of_mvpoly_eval_lem_2 h hN.ne' (even_iff_two_dvd.mpr h2)⟩

theorem aux_lem_22357 : mvpolyMatrixRingHomDef_4 :=
  aux_lem_3733 aux_lem_9715

theorem aux_lem_22306 : matrixDetLinIndepDef_10 :=
  aux_lem_30436 AuxNs4304.aux_lem_5514
    aux_lem_15353
    (aux_lem_24858 AuxNs4304.aux_lem_5514)
    (aux_lem_9902 (aux_lem_1598
      (aux_lem_13308 aux_lem_2128
        (aux_lem_23073 aux_lem_2128
          aux_lem_28800)
        (aux_lem_16928 aux_lem_8900
          aux_lem_22598))))

theorem aux_lem_21234 : intermediateFieldNumberFieldMvpolyDef_23 :=
  aux_lem_20642 aux_lem_19506 aux_lem_3962
    aux_lem_32419 aux_lem_22306 AuxNs4304.aux_lem_712
    aux_lem_7156 aux_sym_2750

theorem aux_lem_28467 : intermediateFieldNumberFieldMatrixDef_5 :=
  aux_lem_977 aux_lem_19506 aux_lem_17499
    aux_lem_22306 AuxNs4304.aux_lem_712 aux_sym_2750

theorem aux_lem_18381 : galoisIntermediateFieldNumberFieldDef_8 := AuxNs4304.aux_lem_10709

theorem aux_lem_22213 : numberFieldPlaceMvpolyDef_39 :=
  aux_lem_23746 aux_lem_18856 aux_lem_32920 aux_lem_17465
    aux_lem_17833 aux_lem_13814
    aux_lem_10336 aux_lem_29634
    aux_lem_21332 aux_lem_29652
    (aux_lem_9869 aux_lem_2968 aux_lem_31799
      aux_lem_31305 aux_lem_32067
      aux_lem_29945 aux_lem_2659
      aux_lem_7517 aux_lem_15473
      aux_lem_19759 aux_lem_2809 aux_lem_30644
      aux_lem_32866)
    aux_lem_23569 aux_lem_23431 aux_lem_30832
    aux_lem_10229 aux_lem_29733 aux_lem_7125
    aux_lem_15460

theorem aux_lem_1992 (h_step_46249 : measureNumberFieldMvpolyDef_2) (h_step_16022 : numberFieldMvpolyMatrixDef_14) :
    numberFieldMvpolyMatrixDef_53 := by
  have h_step_6393 := aux_lem_11528 aux_lem_15788 aux_lem_19742
  have h_step_28865 := aux_lem_4865 aux_lem_15788 h_step_6393
  have h_step_877 : matrixDetComplexDef_26 := aux_lem_22753 AuxNs6580.aux_lem_19622
  have h_step_23585 : numberFieldMvpolyMatrixDef_46 := aux_lem_13451 AuxNs6580.aux_lem_19622
    aux_lem_11827 aux_lem_32424
  have h_step_7988 : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      numberFieldMvpolyMatrixDef_10 g M hM := fun g =>
    ⟨2, two_pos, fun M hM hd => AuxNs4304.aux_lem_23289 hM (even_iff_two_dvd.mpr hd)⟩
  have h_step_31251 := aux_lem_6247 aux_lem_5634 h_step_7988
    aux_lem_15788 h_step_6393 h_step_877 h_step_28865
  exact aux_lem_7347
    (aux_lem_2513 aux_lem_32920 aux_lem_17800
      aux_lem_5114
      (aux_lem_18242 aux_lem_32920 aux_lem_15788
        aux_lem_19742 h_step_877 aux_lem_22357 h_step_23585 h_step_46249 h_step_31251
        aux_lem_11528 aux_lem_4865 aux_lem_5046
        aux_lem_25052 aux_lem_7735
        aux_lem_615 aux_lem_7906)
      aux_lem_28181 aux_lem_4713
      (fun g => aux_lem_14988 (g := g))
      (fun g => AuxNs1953.aux_lem_21241 (g := g)))
    h_step_16022 (fun g => aux_lem_31474 (g := g))

theorem aux_lem_27401 (h_step_46249 : measureNumberFieldMvpolyDef_2) (h_step_16022 : numberFieldMvpolyMatrixDef_14)
    (h_step_29472 : numberFieldMvpolyMatrixDef_35) : numberFieldMvpolyMatrixDef_32 :=
  aux_lem_20986 aux_lt_lem_1242.2 aux_lt_lem_1242.1 aux_lem_18856
    aux_lem_22357 (aux_lem_1992 h_step_46249 h_step_16022) h_step_29472

theorem aux_lem_15684 (h_step_46249 : measureNumberFieldMvpolyDef_2) (h_step_16022 : numberFieldMvpolyMatrixDef_14)
    (h_step_29472 : numberFieldMvpolyMatrixDef_35) (h_step_49295 : numberFieldIdealLogDef_3) : intermediateFieldNumberFieldFinsetDef_2 :=
  aux_lem_32484 aux_lt_lem_1242.2 aux_lt_lem_1242.1 aux_lem_18856
    aux_lem_22357 (aux_lem_1992 h_step_46249 h_step_16022) h_step_29472 h_step_49295 aux_lem_18381
    aux_lem_21234 aux_lem_28467

theorem aux_lem_11495 (h_step_46249 : measureNumberFieldMvpolyDef_2) (h_step_16022 : numberFieldMvpolyMatrixDef_14)
    (h_step_29472 : numberFieldMvpolyMatrixDef_35) (h_step_49295 : numberFieldIdealLogDef_3) : intermediateFieldNumberFieldFinsetDef :=
  aux_lem_1639 aux_lt_lem_1242.2 aux_lt_lem_1242.1 aux_lem_18856
    aux_lem_22357 (aux_lem_1992 h_step_46249 h_step_16022) h_step_29472 h_step_49295 aux_lem_18381
    aux_lem_21234 aux_lem_28467

theorem aux_lem_22830 : numberFieldPlaceMvpolyDef_19 := by
  intro g
  obtain ⟨M₀, h_step_7816, h⟩ := number_field_place_ne_zero_lem_2 aux_lem_18856 aux_lem_32920
    aux_lem_17465
    (aux_lem_10336 aux_lem_17833
      aux_lem_13814)
    aux_lem_29634 aux_lem_21332 aux_lem_29652
    (aux_lem_9869 aux_lem_2968 aux_lem_31799
      aux_lem_31305 aux_lem_32067
      aux_lem_29945 aux_lem_2659
      aux_lem_7517 aux_lem_15473
      aux_lem_19759 aux_lem_2809 aux_lem_30644
      aux_lem_32866)
    aux_lem_23569 aux_lem_23431 aux_lem_30832
    aux_lem_10229 aux_lem_29733 aux_lem_7125
    aux_lem_15460 g
  refine ⟨M₀, h_step_7816, fun M hM hd => ?_⟩
  obtain ⟨N, b, N₁, hN, -, h_step_49430, hloc⟩ := h M hM hd
  refine ⟨N, N₁, hN, h_step_49430, fun τ hτ L _ _ i y hy hζ h_step_45035 F _ _ ρ hρ hnorm m hm => ?_⟩
  obtain ⟨-, a, ha, hfin, -⟩ := hloc τ hτ L i y hy hζ h_step_45035 F ρ hρ hnorm m hm
  exact ⟨a, ha, hfin⟩

theorem aux_lt_lem_708 : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    numberFieldMvpolyMatrixDef_4 g M hM := fun g =>
  ⟨aux_sym_408 g, aux_lt_lem_1204 g, fun M hM hd =>
    aux_lem_19140 g M hM (aux_lem_1341 hM hd)⟩

theorem aux_lem_8201 (hD : mvpolyMatrixComplexDef_37) (hT : matrixComplexCardDef_2)
    (hG : matrixComplexDef_133) (aux_sym_5952 : matrixComplexDef_73) (hK : matrixComplexDef_62)
    (hO : matrixComplexDef_43) : measureNumberFieldMvpolyDef_2 :=
  aux_lem_15074 hD hT hG aux_sym_5952 hK hO aux_lem_15788
    (aux_lem_13451 AuxNs6580.aux_lem_19622 aux_lem_11827
      aux_lem_32424)
    (aux_lem_22753 AuxNs6580.aux_lem_19622)

theorem aux_lem_29458 (hD : mvpolyMatrixComplexDef_37) (hT : matrixComplexCardDef_2)
    (hG : matrixComplexDef_133) (aux_sym_5952 : matrixComplexDef_73) (hK : matrixComplexDef_62)
    (hO : matrixComplexDef_43) (h_step_29472 : auxDef_12294)
    (h_step_17727 : auxDef_3969) : numberFieldMvpolyMatrixDef_32 :=
  aux_lem_27401 (aux_lem_8201 hD hT hG aux_sym_5952 hK hO)
    (aux_lem_31402 h_step_29472 h_step_17727 aux_lem_22830 aux_lt_lem_708).2
    (aux_lem_31402 h_step_29472 h_step_17727 aux_lem_22830 aux_lt_lem_708).1

theorem aux_lem_33531 (hD : mvpolyMatrixComplexDef_37) (hT : matrixComplexCardDef_2)
    (hG : matrixComplexDef_133) (aux_sym_5952 : matrixComplexDef_73) (hK : matrixComplexDef_62)
    (hO : matrixComplexDef_43) (h_step_29472 : auxDef_12294)
    (h_step_17727 : auxDef_3969) (hS : auxDef_7702) : intermediateFieldNumberFieldFinsetDef_2 :=
  aux_lem_15684 (aux_lem_8201 hD hT hG aux_sym_5952 hK hO)
    (aux_lem_31402 h_step_29472 h_step_17727 aux_lem_22830 aux_lt_lem_708).2
    (aux_lem_31402 h_step_29472 h_step_17727 aux_lem_22830 aux_lt_lem_708).1
    (hS aux_lem_15389)

theorem aux_lem_30475 (hD : mvpolyMatrixComplexDef_37) (hT : matrixComplexCardDef_2)
    (hG : matrixComplexDef_133) (aux_sym_5952 : matrixComplexDef_73) (hK : matrixComplexDef_62)
    (hO : matrixComplexDef_43) (h_step_29472 : auxDef_12294)
    (h_step_17727 : auxDef_3969) (hS : auxDef_7702) : intermediateFieldNumberFieldFinsetDef :=
  aux_lem_11495 (aux_lem_8201 hD hT hG aux_sym_5952 hK hO)
    (aux_lem_31402 h_step_29472 h_step_17727 aux_lem_22830 aux_lt_lem_708).2
    (aux_lem_31402 h_step_29472 h_step_17727 aux_lem_22830 aux_lt_lem_708).1
    (hS aux_lem_15389)

end aux_sym_5167.aux_sym_6953
