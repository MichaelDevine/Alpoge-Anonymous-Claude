import Proofs.General.AuxLemmas680
import Proofs.NumberField.NumberFieldPlacePolyIff
import Proofs.NumberField.NumberFieldPlacePolyLe7
import Proofs.NumberField.NumberFieldPlaceLaurentEq
import Proofs.Measure.MeasurableMeasureIntegralEq29
import Proofs.General.AuxLemmas870
import Proofs.MvPolynomial.MvpolyLaurentSubmoduleEq
import Proofs.MvPolynomial.MvpolyMatrixDetIff2
import Proofs.MvPolynomial.MvpolyPowerSeriesLaurentEq
import Proofs.NumberField.NumberFieldPowerSeriesLaurentMem
import Proofs.Derivation.DerivationMvpolyPoly44
import Proofs.MvPolynomial.MvpolyLaurentMatrixEq
import Proofs.Derivation.DerivationMvpolyPoly33
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq35
import Proofs.LaurentSeries.LaurentRingHomCoprime
import Proofs.MvPolynomial.MvpolyLaurentMatrix2
import Proofs.MvPolynomial.MvpolyLaurentLinIndepNeZero
import Proofs.NumberField.NumberFieldPlaceMvpoly73
import Proofs.NumberField.NumberFieldMvpolyLaurentEq
import Proofs.MvPolynomial.MvpolyMatrixDetEq38
import Proofs.MvPolynomial.MvpolyMatrixDetMem11
import Proofs.MvPolynomial.MvpolyIdealFinset6
import Proofs.MvPolynomial.MvpolySubmoduleIdealMem7
import Proofs.NumberField.NumberFieldLogCoeff2

namespace aux_sym_5167.aux_sym_7962.AuxNs1513

theorem aux_sym_7389 : AuxNs5867 where
  aux_sym_6839 := aux_lem_10901
  aux_sym_9890 := aux_lem_22672
  discriminant := aux_lem_3583
  aux_sym_10857 := AuxNs1973
  aux_sym_6976 := aux_lem_8965
  nodal := aux_lem_28662
  aux_sym_3008 := aux_lem_27285
  aux_sym_8827 := aux_lem_14942
  aux_sym_6039 := aux_lem_7782
  aux_sym_1831 := aux_lem_31718
  position := aux_lem_10494
  kernel := aux_lem_18068
  cech := aux_lem_29225
  aux_sym_430 := aux_lem_31516
  aux_sym_1488 := aux_lem_16055
  aux_sym_2370 := aux_lem_19920
  aux_sym_2005 := aux_lem_18463
  aux_sym_1929 := aux_lem_18052
  pointed := aux_lem_9490
  aux_sym_8019 := aux_lem_31372
  aux_sym_1114 := aux_lem_19498

theorem aux_lem_220 : AuxNs287 ∧ aux_sym_126 ∧ auxDef_1326 ∧ aux_sym_8946 ∧ numberFieldDef_54 := by
  have aux_sym_6839 : AuxNs2876 := aux_lem_10901
  have aux_sym_9890 : auxDef_13564 := aux_lem_22672
  have discriminant : AuxNs287 := aux_lem_3583 aux_sym_6839 aux_sym_9890
  have aux_sym_10857 : AuxNs3808 := AuxNs1973
  have aux_sym_6976 : auxDef_11552 := aux_lem_8965 aux_sym_10857
  have nodal : AuxNs6813 := aux_lem_28662 aux_sym_10857
  have aux_sym_3008 : AuxNs6065 := aux_lem_27285 aux_sym_10857
  have aux_sym_8827 : AuxNs2278 := aux_lem_14942 aux_sym_6839
  have aux_sym_6039 : AuxNs4633 := aux_lem_7782 aux_sym_6839 aux_sym_8827
  have aux_sym_1831 : AuxNs1996 := aux_lem_31718 AuxNs3968.AuxNs204.aux_decl_89
  have position : auxDef_171 := aux_lem_10494 aux_sym_1831
  have kernel : auxDef_277 := aux_lem_18068 aux_sym_6839
  have cech : AuxNs41 := aux_lem_29225 aux_sym_1831 kernel
  have aux_sym_430 : AuxNs5932 := aux_lem_31516 AuxNs3968.AuxNs204.aux_decl_89 cech
  have aux_sym_1488 : laurentDef_4 := aux_lem_16055
    AuxNs3968.AuxNs204.aux_decl_89 aux_sym_1831 kernel aux_sym_430
  have aux_sym_2370 : AuxNs495 := aux_lem_19920 AuxNs3968.AuxNs204.aux_decl_89
  have aux_sym_2005 : numberFieldDef_222 := aux_lem_18463 AuxNs3968.AuxNs204.aux_decl_89 aux_sym_2370
  have aux_sym_1929 : numberFieldDef_54 := aux_lem_18052 AuxNs3968.AuxNs204.aux_decl_89 aux_sym_2005
  have pointed : aux_sym_126 := aux_lem_9490
    AuxNs3968.AuxNs204.aux_decl_89 aux_sym_1831 position aux_sym_430 aux_sym_1488 aux_sym_2370 aux_sym_2005
  have aux_sym_8019 : auxDef_1326 := aux_lem_31372
    aux_sym_279.AuxNs3568 aux_sym_279.aux_lem_16388 discriminant aux_sym_6976 nodal aux_sym_3008 aux_sym_6039
    pointed
  have aux_sym_1114 : aux_sym_8946 := aux_lem_19498 aux_sym_8019
  exact ⟨discriminant, pointed, aux_sym_8019, aux_sym_1114, aux_sym_1929⟩

end aux_sym_5167.aux_sym_7962.AuxNs1513
