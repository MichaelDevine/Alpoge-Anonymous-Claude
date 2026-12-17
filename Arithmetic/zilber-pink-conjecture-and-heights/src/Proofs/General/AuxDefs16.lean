import Proofs.General.AuxLemmas613
import Proofs.NumberField.NumberFieldPlaceMvpoly13
import Proofs.MvPolynomial.MvpolyMatrixDet42
import Proofs.General.AuxLemmas373
import Proofs.General.AuxLeLemmas28
import Proofs.MvPolynomial.MvpolyMatrixDetLe5
import Proofs.General.AuxEqLemmas5
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq13
import Proofs.MvPolynomial.MvpolyPolySubmodule5
import Proofs.MvPolynomial.MvpolyMatrixDetExists2
import Proofs.MvPolynomial.MvpolyFinrankSubmodule12
import Proofs.General.AuxLemmas653
import Proofs.MvPolynomial.MvpolyLocalizationAlgHomLe
import Proofs.General.AuxLemmas246
import Proofs.MvPolynomial.MvpolyPolyFinrankLe
import Proofs.General.AuxLemmas231
import Proofs.Derivation.DerivationKaehlerMvpoly6
import Proofs.IntermediateField.IntermediateFieldDerivationPoly6
import Proofs.Valuation.ValuationDerivationPolyEq
import Proofs.General.AuxLemmas63
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly77
import Proofs.Derivation.DerivationMvpolyPolyExists2
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly38
import Proofs.NumberField.NumberFieldPlaceMvpolyLe11
import Proofs.NumberField.NumberFieldPlaceFinrankLe7
import Proofs.MvPolynomial.MvpolyPolyAlgHom5
import Proofs.General.AuxDefs15
import Proofs.General.AuxLeLemmas14
import Proofs.NumberField.NumberFieldPlaceMvpoly12
import Proofs.NumberField.NumberFieldPlaceMvpoly7
import Proofs.NumberField.NumberFieldMvpolyFinrankLe21
import Proofs.Derivation.DerivationMvpolyPoly16
import Proofs.NumberField.NumberFieldPlaceMatrixNeZero6
import Proofs.MvPolynomial.MvpolyPolyIdeal25
import Proofs.Matrix.MatrixDetFinsetLe2
import Proofs.NumberField.NumberFieldPlaceLogLe

namespace aux_sym_5167.AuxNs395
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105 aux_sym_5167.AuxNs105.AuxNs6835 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681

structure AuxStruct332 : Prop where
  traces : AuxNs6212
  aux_sym_8886 : AuxNs6676
  fields : AuxNs4486
  next : auxDef_4566
  aux_sym_426 : AuxNs4883
  initial : mvpolyMatrixCardDef_6
  step : auxDef_1041
  fld_2939 : AuxNs3412
  aux_sym_5421 : AuxNs4308
  aux_sym_2624 : mvpolyCardSumDef_2
  frames : AuxNs2438

structure AuxNs3945 : Prop where
  quot : auxDef_13436
  gradient : auxDef_4948
  aux_sym_10294 : auxDef_833
  field : auxDef_3430
  dual : auxDef_5985
  aux_sym_10853 : AuxNs550

open AuxNs108 in
theorem aux_lem_8052 (a : ℕ) : AuxNs108.mvpolyCardSumDef a (aux_sym_217 a 9) :=
  aux_lem_23472 aux_lem_21760 aux_sym_7066 (aux_lem_30212 (aux_lem_7028 aux_lem_26868) (aux_lem_28387 aux_lem_30585))
    (One.aux_lem_21297 aux_sym_280.aux_sym_10562 One.aux_lem_33053 aux_lem_3626 aux_lem_29914 aux_lem_1705) a _ _
    (aux_lem_22057 (i := 7) aux_sym_7066)
    (aux_lem_8289 aux_lem_31905 aux_sym_7066 a _ _ (aux_lem_22057 (i := 4) aux_sym_7066)
      (aux_lem_24392 (aux_sym_2892.aux_lem_1603 aux_sym_7066) a AuxNs1934.AuxNs47.aux_lem_6583 AuxNs6735.aux_lem_29021
        AuxNs6735.aux_lem_24506 _ fun _ => le_rfl))
    (aux_lem_33422
    ⟨aux_lem_643, aux_lem_7077, aux_lem_938, aux_lem_4893, aux_lem_6527, AuxNs5072.aux_lem_29412, aux_lem_27391,
      aux_lem_18038⟩ a _ fun _ => le_rfl)

theorem aux_lem_7117 : AuxNs333.mvpolyAevalDef_2 :=
  AuxNs333.aux_lem_33523 AuxNs333.aux_lem_3911 AuxNs333.aux_decl_865

theorem aux_lem_12362 (t : AuxStruct332) : auxDef_12403 :=
  have s := aux_sym_2892.aux_lem_1603 aux_sym_7066
  have rank := AuxNs333.aux_lem_29096 aux_lem_7117
  t.frames aux_lem_21760 aux_sym_7066 AuxNs296.aux_lem_24686 s.height AuxNs6835.AuxNs279.aux_lem_19071 (t.aux_sym_5421 aux_sym_6479.aux_sym_340.aux_lem_33396)
    t.aux_sym_2624 aux_lem_15393 fun a =>
    have aux_sym_7596 := aux_lem_12591 a _ _ (aux_lem_22057 (i := 0) (j := 4) aux_sym_7066)
    have aux_sym_6031 := (aux_lem_22057 (a := a) (i := 9) (j := 10) aux_sym_7066).1
    t.fld_2939 aux_lem_21760 t.initial AuxNs6835.AuxNs279.aux_lem_31787 a (aux_sym_217 a 9) aux_sym_6031
      (t.step aux_lem_21760 a _ aux_sym_6031
        (t.fields aux_lem_21760 (AuxNs333.aux_sym_6893 rank) (AuxNs285.AuxNs333.aux_lem_21730 rank)
          (t.traces (AuxNs5399.aux_lem_8192 aux_lem_30585)) a _ _ (aux_lem_22057 (i := 4) aux_sym_7066)
          (t.aux_sym_8886 AuxNs1934.AuxNs47.aux_lem_6583 a _ _ (aux_lem_22057 (i := 3) aux_sym_7066) (aux_lem_15423 s a s.height 2)
            (aux_lem_12761 s a 1) (aux_lem_6590 s a) (aux_lem_15423 s a s.inverse 2)
            (s.factor a _ _ (aux_lem_22057 (i := 1) aux_sym_7066) (aux_lem_15423 s a s.root 0) (aux_lem_15423 s a s.height 0)))
          (aux_lem_28655 (AuxNs5957.aux_lem_10528 AuxNs5957.aux_lem_7385 AuxNs5957.aux_lem_18846 AuxNs5957.aux_sym_5419
            AuxNs5957.aux_lem_28544) AuxNs5957.aux_lem_7385 AuxNs5957.aux_lem_4631 a _ _ (aux_lem_22057 (i := 1) aux_sym_7066)
            (aux_lem_6327 AuxNs333.aux_lem_3911 AuxNs32.aux_lem_30382 a _ _ (aux_lem_22057 (i := 0) aux_sym_7066)))
          aux_sym_7596.1 aux_sym_7596.2)
        (aux_lem_8052 a) (t.next aux_sym_7037.AuxNs279.aux_sym_23 a _ _ (aux_lem_22057 (i := 0) aux_sym_7066)))
      (t.aux_sym_426 a _ _ (aux_lem_22057 (i := 2) aux_sym_7066) (aux_lem_15423 s a s.root 1) (aux_lem_12761 s a 0))

theorem aux_lem_7388 (t : AuxNs3945) (frames : auxDef_12403) : auxDef_1813 :=
  have s := aux_sym_2892.aux_lem_1603 aux_sym_7066
  ⟨AuxNs3439.aux_lem_17741 AuxNs5957.aux_sym_1777 AuxNs5957.aux_lem_4631 _
      (t.dual aux_lem_21760 aux_sym_7066 AuxNs6103.aux_lem_24285 AuxNs6103.aux_lem_6597 aux_lem_33321 s.kernel
        s.parameters aux_lem_27425 aux_lem_15262 t.field t.quot frames),
    t.aux_sym_10294 aux_lem_21760 aux_sym_7066 aux_lem_24110 t.quot t.gradient
      (aux_lem_8116 aux_lem_7117) frames, t.aux_sym_10853 aux_lem_21760 t.quot frames⟩

end aux_sym_5167.AuxNs395
