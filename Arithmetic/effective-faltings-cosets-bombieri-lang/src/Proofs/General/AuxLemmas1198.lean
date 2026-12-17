module
public import Proofs.General.AuxLemmas1097
public import Proofs.General.AuxLemmas1138
public import Proofs.General.AuxLemmas1135
public import Proofs.General.AuxLemmas1172
public import Proofs.Polynomial.PolyPrimeFinset5
public import Proofs.Weierstrass.WeierstrassLogLt
public import Proofs.NumberField.NumberFieldValuationPoly15
public import Proofs.Weierstrass.WeierstrassLogFinsetLe
public import Proofs.Polynomial.PolyLogFinsetLe4
public import Proofs.Weierstrass.WeierstrassMatrixLogLt
public import Proofs.Computability.Computable100
public import Proofs.Prime.PrimeCoprimeFinsetLt2
public import Proofs.Finset.LogFinsetEq
public import Proofs.Prime.PrimeLogFinsetLe8
public import Proofs.Computability.LogComputableFinset
public import Proofs.General.AuxLemmas1204
public import Proofs.General.AuxEqLemmas27
public import Proofs.NumberField.NumberFieldPlacePolyLe22
public import Proofs.Computability.Computable83
public import Proofs.NumberField.NumberFieldFinrankFinset5
public import Proofs.NumberField.NumberFieldValuationFinrankLt2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe17
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankEqZero
public import Proofs.Computability.ComputableFinsetSum7
public import Proofs.Polynomial.PolyFinsetCardLe6
public import Proofs.Polynomial.PolyFinsetCard11

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_17263 : auxDef_4702 :=
  aux_lem_2797 aux_lem_33243 aux_lem_12487
    aux_lem_19079 aux_lem_1552 aux_lem_20631
    aux_lem_10171 aux_lem_26804 aux_lem_14617
    aux_lem_27606 aux_lem_31759

theorem aux_lem_18228 : auxDef_10549 :=
  aux_lem_11043 aux_lem_33243 aux_lem_12487
    aux_lem_19079 aux_lem_1552 aux_lem_20631
    aux_lem_10171 aux_lem_26804 aux_lem_14617
    aux_lem_27606
    aux_lem_3218 aux_lem_24027

theorem aux_lem_32667 : auxDef_9518 :=
  aux_lem_13004 aux_lem_33243 aux_lem_12487
    aux_lem_19079 aux_lem_1552 aux_lem_20631
    aux_lem_10171 aux_lem_26804 aux_lem_14617
    aux_lem_27606
    aux_lem_3598 aux_lem_29359

theorem aux_lem_28175 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : auxDef_2528 c) :
    auxDef_3362 (auxDef_13089 (auxDef_11543 K 1) c) :=
  aux_lem_17263 _ c (aux_lem_3691 _ (aux_lem_12240 K hK)) hc

theorem aux_lem_15348 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : numberFieldPolyFinrankDef_61 1 3 {2} c) :
    logFinsetSumDef_3 (auxDef_8342 (auxDef_11543 K 1) c) :=
  aux_lem_18228 _ c (aux_lem_3691 _ (aux_lem_12240 K hK)) hc

theorem aux_lem_9105 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) (E : ℕ) (hE : polyCoeffDef_33 E) :
    primeDef_110 (auxDef_10348 (auxDef_11543 K 1) E) :=
  aux_lem_32667 _ E
    (aux_lem_3691 _ (aux_lem_12240 K hK)) hE

theorem aux_lem_18951 : auxDef_9012 :=
  aux_sym_8009 aux_lem_21455

theorem aux_lem_32454 : auxDef_11147 :=
  aux_lem_23812 aux_lem_21455 aux_lem_6885

theorem aux_lem_11956 : auxDef_10294 :=
  aux_lem_28938 aux_lem_21455
    aux_lem_2915

theorem aux_lem_33154 : auxDef_365 :=
  aux_lem_15358 aux_lem_8607
    aux_lem_26535

theorem aux_lem_17811 : auxDef_4580 :=
  aux_lem_1658 aux_lem_4547 aux_lem_30903

theorem aux_lem_13377 : auxDef_1960 :=
  aux_lem_30783 aux_lem_4547 aux_lem_30903
    aux_lem_17967 aux_lem_13222

theorem aux_lem_14197 : auxDef_605 :=
  aux_lem_15860 aux_lem_4547 aux_lem_30903
    aux_lem_17967 aux_lem_17669

theorem aux_lem_9606 : auxDef_2410 :=
  aux_lem_18306 aux_lem_26823
    aux_lem_28461

end AuxNs3019
