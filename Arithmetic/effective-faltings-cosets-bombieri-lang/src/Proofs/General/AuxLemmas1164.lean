module
public import Proofs.General.AuxLemmas1121
public import Proofs.MvPolynomial.MvpolyPrimeFilterEq
public import Proofs.MvPolynomial.MvpolyZmodPrimeEq2
public import Proofs.Finset.FinsetSumProdIff
public import Proofs.MvPolynomial.MvpolyPrimeFilter
public import Proofs.Polynomial.PolyLocalizationAlgHom2
public import Proofs.Polynomial.PolyZmodPrime5
public import Proofs.Polynomial.PolyPrimeFinsetLe5
public import Proofs.Finset.FinsetSumLe22
public import Proofs.Polynomial.PolyRingHomAlgHomLt
public import Proofs.Polynomial.PolyRingHomAlgHomEqZero2
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq36
public import Proofs.Polynomial.PolyPrimeFinset7
public import Proofs.Polynomial.PolyPrimeComplexEq2
public import Proofs.General.AuxLemmas1124
public import Proofs.Polynomial.PolyFinsetCardLe4
public import Proofs.Polynomial.PolyFinsetIff
public import Proofs.MvPolynomial.MvpolyZmodPrimeLe2
public import Proofs.MvPolynomial.MvpolyPolySubmoduleLt3
public import Proofs.MvPolynomial.MvpolyPolyZmodLe2
public import Proofs.MvPolynomial.MvpolyPolyPrime7
public import Proofs.MvPolynomial.MvpolyPrimeFinsetNeZero
public import Proofs.NumberField.NumberFieldValuationPolyLe17
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe52
public import Proofs.NumberField.NumberFieldPlaceValuation15
public import Proofs.NumberField.NumberFieldPolyFinrankMem2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe56
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe59
public import Proofs.Polynomial.PolyPrimeEventuallyLe
public import Proofs.MvPolynomial.MvpolyPolyMatrixInjective2
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq55
public import Proofs.MvPolynomial.MvpolyPolyPrimeEq3
public import Proofs.MvPolynomial.MvpolyFinsetCoeff23
public import Proofs.General.AuxLemmas1107

@[expose] public section

namespace AuxNs3019

theorem aux_lem_24817 (h : polyEvalDef_38) :
    polyDef_135 :=
  aux_lem_7687 aux_lem_4238 aux_lem_8222
    aux_lem_28919 aux_lem_11873 aux_lem_16949 aux_lem_6858
    aux_lem_6459 aux_lem_28576 aux_lem_5214
    aux_lem_32097 aux_lem_7196 aux_lem_32793 h

theorem aux_lem_24672 : polyPrimeEvalDef_12 :=
  aux_lem_25165 aux_lem_16949 aux_lem_6858
    aux_lem_4538

theorem aux_lem_24494 (h : polyEvalDef_38) :
    polyPrimeEvalDef_9 :=
  aux_lem_11853 (fun h' => aux_lem_24817 h')
    aux_lem_24672 aux_lem_12093 h

theorem aux_lem_5947 (h : polyEvalDef_38) :
    auxDef_1942 :=
  aux_lem_31186 (fun h' => aux_lem_24817 h')
    aux_lem_21333 aux_lem_24309 h

theorem aux_lem_12021 (h : auxDef_11699) : mvpolyDef_345 :=
  aux_lem_23544 aux_lem_4238 aux_lem_8222
    aux_lem_28919 aux_lem_11873 aux_lem_16949 aux_lem_6858
    aux_lem_6459 aux_lem_28576 aux_lem_2463
    aux_lem_26869 aux_lem_22984 aux_lem_14006
    aux_lem_33342 aux_lem_9954 aux_lem_3178
    aux_lem_3635 aux_lem_6396 aux_lem_17658
    aux_lem_4430 aux_lem_26497 aux_lem_16436
    aux_lem_16110 aux_lem_27512 aux_lem_28517
    aux_lem_15896 h

end AuxNs3019
