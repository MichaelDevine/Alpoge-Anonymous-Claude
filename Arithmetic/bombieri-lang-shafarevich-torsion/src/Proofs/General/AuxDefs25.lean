import Proofs.General.AuxLemmas469
import Proofs.NumberField.NumberFieldMvpolyPowerSeries2
import Proofs.General.AuxLemmas364
import Proofs.WittVector.WittMvpolyPolyEq23
import Proofs.General.AuxLeLemmas10
import Proofs.WittVector.WittMvpolyPoly11
import Proofs.WittVector.WittMvpolySubmoduleLe10
import Proofs.NumberField.NumberFieldMvpolyExpEq
import Proofs.General.AuxLeLemmas23
import Proofs.WittVector.WittMvpolyPoly
import Proofs.MvPolynomial.MvpolyPolyFinset5
import Proofs.WittVector.WittMvpolyPolyEqZero
import Proofs.WittVector.WittMvpolySubmodule49
import Proofs.MvPolynomial.MvpolyPolyRingHom24
import Proofs.MvPolynomial.MvpolyPolyRingHom12
import Proofs.NumberField.NumberFieldMvpolyFinrankLe12
import Proofs.WittVector.WittMvpolyPolyMem4
import Proofs.WittVector.WittMvpolyPolyEq17
import Proofs.WittVector.WittMvpolyPoly29
import Proofs.WittVector.WittNumberFieldMvpolyMem
import Proofs.WittVector.WittMvpolyPoly31
import Proofs.WittVector.WittMvpolyIdealEq
import Proofs.WittVector.WittMvpolyPolyEq7
import Proofs.WittVector.WittMvpolyPoly25
import Proofs.Prime.PrimeMod4
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.WittVector.WittMvpolyMatrixEq6
import Proofs.MvPolynomial.MvpolyMatrixDetEq34
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq14
import Proofs.NumberField.NumberFieldPlaceFinrank23
import Proofs.General.AuxLemmas74
import Proofs.Polynomial.PolyPowerSeriesCoeff
import Proofs.MvPolynomial.MvpolyPolyFinset7
import Proofs.Polynomial.PolyAlgHomFinset
import Proofs.Polynomial.PolyMatrixFinset2
import Proofs.Polynomial.PolyPowerSeriesMatrix
import Proofs.Polynomial.PolyPowerSeriesMatrixEqZero2
import Proofs.Prime.PrimeCoprimeFinsetLe
import Proofs.Polynomial.PolyPowerSeriesMatrixEq
import Proofs.Polynomial.PolyPowerSeriesMatrixEqZero
import Proofs.General.AuxLtLemmas2
import Proofs.Polynomial.PolyCoeffEvalEq
import Proofs.Polynomial.PolyPowerSeriesMatrixEq2
import Proofs.Polynomial.PolyPowerSeriesFinsetEq2
import Proofs.Prime.PrimeFinsetSumLt
import Proofs.Polynomial.PolyPowerSeriesFinsetEq
import Proofs.General.AuxLemmas373
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq5
import Proofs.MvPolynomial.MvpolyPolyRingHom3
import Proofs.WittVector.WittMvpolyLocalization
import Proofs.NumberField.NumberFieldPlaceFinset
import Proofs.WittVector.WittMvpolySubmoduleMono
import Proofs.General.AuxLemmas567
import Proofs.NumberField.NumberFieldFinrankLogLe2
import Proofs.NumberField.NumberFieldPlaceFinrankLe31
import Proofs.NumberField.NumberFieldPlaceFinrankLe22
import Proofs.NumberField.NumberFieldPlaceFinrankLe20
import Proofs.NumberField.NumberFieldPolyLinearMap

namespace aux_sym_5167.AuxNs108
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105 aux_sym_5167.AuxNs105.AuxNs6835 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681

structure AuxStruct37 : Prop where
  choice : auxDef_3755
  model : auxDef_1115
  gate : auxDef_8041
  aux_sym_2624 : AuxNs3470

structure AuxStruct52 : Prop where
  congruence : auxDef_13101
  aux_sym_5318 : AuxNs522
  aux_sym_5639 : AuxNs2497
  minor : AuxNs1434
  aux_sym_7738 : AuxNs4785
  aux_sym_2912 : AuxNs2122
  aux_sym_5043 : AuxNs1297
  row : auxDef_769
  aux_sym_5421 : auxDef_12945
  symbols : AuxNs763

structure AuxStruct254 : Prop where
  tangent : auxDef_1953
  aux_sym_8474 : AuxNs3399
  next : auxDef_11361
  zero : AuxNs698
  relation : AuxNs2744
  aux_sym_2690 : mvpolyMatrixAevalDef_5
  height : numberFieldMvpolyFinrankDef_15
  mono : matrixDef_47
  step : AuxNs4864
  aux_sym_7831 : AuxNs4548
  aux_sym_5639 : auxDef_3511

theorem aux_lem_33422 (s : AuxStruct55) (a : ℕ) : AuxNs5983 (aux_sym_217 a 7) (numberFieldPlaceFinrankDef_51 a) := by
  have up : ∀ i j, i < j → AuxNs57 a (aux_sym_217 a i) (aux_sym_217 a j) := fun _ _ h => aux_lem_22057 aux_sym_7066 h
  have clear := AuxNs272.aux_lem_30010 aux_lem_22519
  have root := aux_lem_10700 a _ _ (up 0 1 (by norm_num))
  exact aux_lem_14260 s aux_lem_13367 aux_lem_21760 (aux_lem_2661 aux_lem_26868)
    (AuxNs5399.aux_lem_8192 aux_lem_30585) AuxNs3439.aux_lem_29469 aux_sym_286.aux_lem_3898 aux_sym_7066
    aux_lem_17180 AuxNs4522.aux_lem_8883 AuxNs4522.AuxNs2212 AuxNs4522.aux_lem_13313
    AuxNs4522.aux_lem_24118 AuxNs4522.aux_lem_8618 AuxNs4522.aux_lem_6105 AuxNs4522.aux_lem_6098
    aux_lem_13810
    (aux_lem_27696 a _ _ (up 2 5 (by norm_num)) (aux_lem_32485 a _ _ (up 1 2 (by norm_num)) root))
    (aux_lem_16683 (aux_lem_21207 aux_lem_16251 aux_lem_13205) a _ _ (up 3 6 (by norm_num))
      (aux_lem_22594 a _ _ (up 1 3 (by norm_num)) root)
      (aux_lem_23785 a _ _ (up 2 3 (by norm_num)) (aux_lem_22594 a _ _ (up 1 2 (by norm_num)) root))
      (aux_lem_29352 clear a _ _ (up 1 3 (by norm_num))
        (AuxNs4522.aux_lem_17111 a _ _ (up 0 1 (by norm_num))))
      (aux_lem_3422 clear aux_sym_9444.elim a _ _ (up 0 3 (by norm_num))))

theorem aux_lem_3046 (f : AuxStruct55) (s : AuxStruct37) (a : ℕ) : mvpolyCardSumDef a (aux_sym_217 a 8) :=
  s.gate aux_lem_21760 aux_sym_7066 (s.choice (aux_lem_7028 aux_lem_26868) (aux_lem_28387 aux_lem_30585))
    (One.aux_lem_21297 aux_sym_280.aux_sym_10562 One.aux_lem_33053 aux_lem_3626 aux_lem_29914 aux_lem_1705) a _ _
    (aux_lem_22057 (i := 7) aux_sym_7066)
    (s.model aux_lem_31905 aux_sym_7066 a _ _ (aux_lem_22057 (i := 4) aux_sym_7066)
      (aux_lem_24392 (aux_sym_2892.aux_lem_1603 aux_sym_7066) a AuxNs1934.AuxNs47.aux_lem_6583 AuxNs6735.aux_lem_29021
        AuxNs6735.aux_lem_24506 _ fun _ => le_rfl))
    (aux_lem_33422 f a _ fun _ => le_rfl)

open One AuxNs6835.AuxNs276 in
theorem aux_lem_20424 (s : AuxStruct52) : AuxNs276 :=
  have split := aux_lem_27344 aux_lem_11689 aux_lem_24694
  have roots := aux_lem_25256 aux_decl_577 aux_lem_20543 aux_lem_15126 aux_lem_13249 aux_lem_17598 aux_lem_13033 aux_lem_11641
    aux_lem_22756 aux_lem_31001 aux_lem_27680 aux_lem_24694 split aux_lem_10444
  have aux_sym_5318 := s.aux_sym_5318 aux_lem_12422 split
  have aux_sym_5639 := s.aux_sym_5639 aux_lem_12422 aux_sym_5318 roots.1 roots.2 (s.congruence aux_lem_24694 split aux_lem_10444)
  s.symbols aux_lem_12422 (s.aux_sym_5421 aux_sym_5639 (s.minor aux_sym_5318) s.aux_sym_7738 s.aux_sym_5043 (s.row aux_sym_5639 s.aux_sym_2912))

theorem AuxNs3189.mono {r n C E C' E' : ℕ} (h : AuxNs3189 r n C E) (hC : C ≤ C') (hE : E ≤ E') :
    AuxNs3189 r n C' E' := fun k F _ _ _ _ _ hr x h₀ h₁ => by
  have low := (AuxNs21.aux_sym_6226 E' k).2.2.2.1 C E hE
  have high := (AuxNs21.aux_sym_6226 E' k).2.1 C C' hC
  have := h k F hr x h₀ h₁
  unfold AuxNs21.aux_sym_217 numberFieldFinrankLogDef_102 at low high
  linarith

theorem aux_lem_31149 (f : AuxStruct55) (g : AuxStruct37) (y : AuxStruct52) (s : AuxStruct254) :
    (∀ r n, AuxNs3189 r n (auxDef_3674 r n) (auxDef_7309 r n)) ∧ auxDef_1802 :=
  have fibre := aux_sym_2892.aux_lem_1603 aux_sym_7066
  have main := s.aux_sym_7831 aux_lem_21760 (s.next AuxNs279.aux_sym_23)
    (fun d => s.zero d _ _ (aux_lem_22057 (i := 2) aux_sym_7066) (aux_lem_15423 fibre d fibre.root 1) (aux_lem_12761 fibre d 0))
    s.height (s.step aux_lem_21760 aux_sym_7066 s.tangent
      (fun d => s.relation s.aux_sym_8474 d _ _ (aux_lem_22057 (i := 2) aux_sym_7066) (aux_lem_15423 fibre d fibre.height 1)
        (aux_lem_12761 fibre d 0))
      s.aux_sym_2690 s.height s.mono (aux_lem_20424 y) (g.aux_sym_2624 aux_lem_21760 aux_sym_7066 (aux_lem_3046 f g)))
  ⟨main, fun r n => (main r n).mono (s.aux_sym_5639 aux_sym_7066 r n).1 (s.aux_sym_5639 aux_sym_7066 r n).2⟩

end aux_sym_5167.AuxNs108
