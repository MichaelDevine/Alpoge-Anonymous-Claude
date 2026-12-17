module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeriesEq4
public import Proofs.General.AuxLemmas1279
public import Proofs.General.AuxLemmas1267
public import Proofs.MvPolynomial.MvpolyLocalizationAlgHom3
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries4
public import Proofs.Polynomial.PolyPowerSeriesMatrix4
public import Proofs.Weierstrass.WeierstrassPolyPowerSeriesEq
public import Proofs.Polynomial.PolyPowerSeriesComplexEq
public import Proofs.Weierstrass.WeierstrassPowerSeriesZmodNeZero
public import Proofs.Weierstrass.WeierstrassComplexNhds
public import Proofs.General.AuxLemmas1270
public import Proofs.Weierstrass.WeierstrassPowerSeriesLaurentEqZero
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix33
public import Proofs.General.AuxLemmas1052
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2

@[expose] public section

namespace AuxNs3019

private theorem aux_lem_25656 (hE : ringHomComplexDef_16)
    (hT : auxDef_3345) (hC : powerSeriesLaurentPrimeDef_2)
    (hS : laurentPrimeComplexDef) (hM : primeComplexAnalyticDef_2) (hF : complexAnalyticEventuallyDef_21)
    (hB : polyPowerSeriesComplexDef) :
    powerSeriesLaurentPrimeDef_9 :=
  hT hE (aux_lem_13581 hC hS hM hF hB aux_lem_791 aux_lem_10814)

private theorem aux_lem_6560 (hS : laurentPrimeComplexDef)
    (hG : weierstrassComplexDef_6) (hL : weierstrassZmodPrimeDef_3) : powerSeriesLaurentPrimeDef_9 :=
  aux_lem_25656 aux_lem_4394
    aux_lem_19421 aux_lem_10643 hS
    (aux_lem_21372 hG aux_lem_19463 hL aux_lem_3020)
    aux_lem_3648 aux_lem_4041

theorem aux_lem_28857 : powerSeriesLaurentPrimeDef_9 :=
  aux_lem_6560 aux_lem_31576
    (aux_lem_29161 aux_sym_6140)
    (aux_lem_32016 (aux_lem_6794 aux_sym_6140)
      aux_lem_19463)

end AuxNs3019
