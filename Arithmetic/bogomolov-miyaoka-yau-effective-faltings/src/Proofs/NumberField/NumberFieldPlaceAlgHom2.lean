import Proofs.IntermediateField.IntermediateFieldMvpolyComplexMem
import Proofs.General.Prod3
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly74
import Proofs.IntermediateField.IntermediateFieldValuationAlgHom7
import Proofs.Measure.MeasurableMeasureIntegrable55
import Proofs.Measure.MeasureIntegrableIntegralEq30
import Proofs.Measure.MeasureDetLinearMap2
import Proofs.Measure.MeasureIntegrableIntegralEq31
import Proofs.Topology.ComplexCompactDistNeZero
import Proofs.LinearMap.FinrankLinearMapRingHomBijective
import Proofs.Derivation.DerivationKaehlerMatrixEq3
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq10
import Proofs.Derivation.DerivationMatrixFinsetEq2
import Proofs.Derivation.DerivationMatrixFinsetEq4
import Proofs.Kaehler.KaehlerLinearMapRingHom2
import Proofs.Derivation.DerivationRingHomAlgHomEq
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationLe
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalization3
import Proofs.Valuation.ValuationDerivationMatrixMem2
import Proofs.Valuation.ValuationDerivationKaehler
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq9
import Proofs.Valuation.ValuationDerivationMatrixEq2
import Proofs.Valuation.ValuationDerivationMatrixMem3
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq28
import Proofs.MvPolynomial.MvpolyFinsetFinsuppEq3
import Proofs.MvPolynomial.MvpolyIdealRingHom31
import Proofs.Derivation.DerivationMvpolyMatrix66
import Proofs.Derivation.DerivationMvpolyComplexEq3
import Proofs.Matrix.MatrixDetLinearMap16
import Proofs.Derivation.DerivationAlgHomComplexEq
import Proofs.Complex.AlgHomSubalgebraComplexEq
import Proofs.Derivation.DerivationMvpolyDetEq
import Proofs.IntermediateField.IntermediateFieldDerivationRingHom3
import Proofs.Valuation.ValuationSubmoduleLinIndepEq2
import Proofs.General.RingHomAlgHomSubringMem
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler5
import Proofs.Derivation.DerivationMatrixFinsetEq3
import Proofs.Complex.AlgHomComplex4
import Proofs.Complex.AlgHomComplex5
import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq9
import Proofs.Complex.AlgHomComplexFinsetEq
import Proofs.Valuation.ValuationIdealAlgHom2

open aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs4562

namespace aux_sym_5167.AuxNs4944

theorem aux_sym_5867 : AuxStruct276 where
  monomial := aux_lem_20567
  equations := aux_lem_24521
  differentials := AuxNs4562.aux_sym_5867.differentials
  parameters := aux_lem_31917
  trdeg := aux_lem_31990
  centre := AuxNs5514
  discrete := aux_lem_8665
  aux_sym_871 := aux_lem_31932 aux_lem_11558 AuxNs4562.aux_sym_5867.fld_238 aux_lem_4115
  dependent := AuxNs1553
  aux_sym_6358 := AuxNs3793
  aux_sym_4082 := AuxNs6668
  aux_sym_4284 := aux_sym_4284
  aux_sym_4031 := aux_sym_4031
  aux_sym_10028 := aux_sym_10028

theorem aux_sym_7389 : AuxNs5867 where
  aux_sym_9231 := AuxNs2575
  parts := AuxNs4857
  change := aux_lem_7859
  aux_sym_9194 := AuxNs2981
  partition := AuxNs1928
  implicit := AuxNs3887
  aux_sym_1781 := AuxNs4293
  dual := AuxNs4594
  aux_sym_6442 := AuxNs3479
  aux_sym_5255 := AuxNs2125
  transport := AuxNs561
  extend := AuxNs4629
  embed := AuxNs1418
  aux_sym_4501 := AuxNs2843
  aux_sym_5326 := aux_lem_31947
  split := AuxNs5936
  residueField := AuxNs2502
  residue := AuxNs3694
  bounded := AuxNs557
  aux_sym_2805 := AuxNs3993
  scale := AuxNs3250
  aux_sym_5148 := AuxNs1465
  aux_sym_2018 := AuxNs1633
  aux_sym_3112 := AuxNs5516
  transition := AuxNs5470
  aux_sym_5758 := AuxNs5814
  overlap := AuxNs1274
  aux_sym_9252 := aux_lem_23294
  aux_sym_3917 := AuxNs6672
  root := AuxNs4394
  aux_sym_6042 := AuxNs5007
  wedge := AuxNs1598
  decompose := AuxNs6864
  aux_sym_1983 := aux_lem_26983
  aux_sym_668 := aux_lem_20035
  aux_sym_4765 := AuxNs6873
  aux_sym_2607 := aux_lem_12849
  aux_sym_7611 := AuxNs3936

theorem aux_sym_3917 : algHomComplexSumDef_2 := (aux_lem_11647 aux_sym_5867 aux_sym_7389).1

theorem aux_sym_1983 : algHomComplexDef_8 := (aux_lem_11647 aux_sym_5867 aux_sym_7389).2.1

theorem aux_sym_668 : AuxNs1184 := (aux_lem_11647 aux_sym_5867 aux_sym_7389).2.2.1

theorem aux_sym_2607 : complexDef_24 := (aux_lem_11647 aux_sym_5867 aux_sym_7389).2.2.2.1

theorem aux_sym_7611 : complexDef_493 := (aux_lem_11647 aux_sym_5867 aux_sym_7389).2.2.2.2

theorem exists_of_number_field_place_lem_2 (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : AuxNs400 L K)
    (Δ : AuxNs4000 X) (n : ℕ) (hΔ : auxDef_6863 Δ n) (F : Type) [Field F] [NumberField F] [Algebra F L]
    (S : Finset (NumberField.FinitePlace F)) (h : IsDense X {y | numberFieldPlaceIdealDef_6 Δ S y}) :
    ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : _), auxDef_3994 Δ n m ω f :=
  have := (algebraMap L ℂ).charZero
  (aux_sym_2607 L K X Δ n hΔ).1 ((aux_lem_704 L K X Δ n hΔ).1 F S h)

end aux_sym_5167.AuxNs4944
