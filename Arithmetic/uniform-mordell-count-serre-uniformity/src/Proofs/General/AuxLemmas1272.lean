module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly14
public import Proofs.PowerSeries.PowerSeriesCoeff
public import Proofs.Weierstrass.WeierstrassPolyPowerSeriesEq2
public import Proofs.Weierstrass.WeierstrassPolyPowerSeriesEq3
public import Proofs.General.AuxLemmas1256
public import Proofs.Weierstrass.WeierstrassPowerSeriesLaurentMem
public import Proofs.Weierstrass.WeierstrassPowerSeriesLaurentDefs
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries5
public import Proofs.Weierstrass.WeierstrassFinsetSum
public import Proofs.Weierstrass.WeierstrassMatrixZmod4
public import Proofs.Weierstrass.WeierstrassMatrixSubmoduleIff2
public import Proofs.Weierstrass.WeierstrassDerivationPolyEq
public import Proofs.Weierstrass.WeierstrassPrimeFinsetNeZero
public import Proofs.Derivation.DerivationPolyPowerSeries4
public import Proofs.Polynomial.PolyAlgHomCoeff2
public import Proofs.Polynomial.PolyAlgHomFinset2
public import Proofs.Weierstrass.WeierstrassNumberFieldIdeal2
public import Proofs.Weierstrass.WeierstrassMatrixLinIndepIff
public import Proofs.Weierstrass.WeierstrassPolyEq
public import Proofs.Weierstrass.WeierstrassMvpolyPoly2
public import Proofs.Matrix.MatrixLinIndepLinearMapEq
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2
public import Proofs.General.AuxLemmas1052

@[expose] public section

namespace AuxNs3019

private theorem aux_lem_9169 : weierstrassComplexDef_6 :=
  aux_lem_29161 aux_sym_6140

private theorem aux_lem_20847 : weierstrassPrimeFinsetDef_3 :=
  aux_lem_23259
    (aux_lem_19876 aux_lem_12242 aux_lem_9169
      (aux_lem_6794 aux_sym_6140))

private theorem aux_lem_28391 : primeDef_90 :=
  aux_lem_24404 aux_lem_9169

private theorem aux_lem_17256 : powerSeriesLaurentPrimeDef_4 :=
  aux_lem_10179 aux_lem_12076 aux_lem_28391
    aux_lem_20847 aux_lem_14016 aux_lem_33381
    aux_lem_4076 aux_lem_31170 aux_lem_14931
    aux_lem_12399

private theorem aux_lem_18557 : powerSeriesLaurentPrimeDef_7 :=
  aux_lem_33276 aux_lem_12076
    (aux_lem_26919 aux_lem_17212
      (aux_lem_1262 aux_lem_31308))
    (aux_lem_7433 aux_lem_20847)

private theorem aux_lem_23094 : powerSeriesLaurentPrimeDef :=
  aux_lem_6148 aux_lem_20847
    (aux_lem_6821 aux_lem_12076 aux_lem_28391
      aux_lem_17256)

theorem aux_lem_8011 : polyPowerSeriesLaurentDef_3 :=
  aux_lem_32652 aux_lem_18557 aux_lem_23094
    aux_lem_28857

end AuxNs3019
