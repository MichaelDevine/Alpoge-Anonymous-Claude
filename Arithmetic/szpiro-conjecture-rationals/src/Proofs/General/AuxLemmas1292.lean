module
public import Proofs.General.AuxLemmas1094
public import Proofs.General.AuxLemmas1298
public import Proofs.Weierstrass.WeierstrassValuationExpDefs2
public import Proofs.Weierstrass.WeierstrassMatrixTendstoEq2
public import Proofs.Weierstrass.WeierstrassTendstoNhds2
public import Proofs.Norm.NormLogLe2
public import Proofs.General.AuxEqLemmas26
public import Proofs.Weierstrass.WeierstrassMatrix2
public import Proofs.Weierstrass.WeierstrassMatrixDetEq2
public import Proofs.MvPolynomial.MvpolyMatrixDetExists7
public import Proofs.MvPolynomial.MvpolyMatrixDetEq49
public import Proofs.MvPolynomial.MvpolyPolyMatrix137
public import Proofs.MvPolynomial.MvpolyMatrixDet170
public import Proofs.MvPolynomial.MvpolyLinIndepRingHom2
public import Proofs.Weierstrass.WeierstrassFinrankLinearMapLt2
public import Proofs.General.LogLe33
public import Proofs.Weierstrass.WeierstrassPrimeFinset3
public import Proofs.Weierstrass.WeierstrassTendstoNhdsLe2
public import Proofs.Weierstrass.WeierstrassEventuallyNhdsLe
public import Proofs.Prime.PrimeCoprimeLogEq4
public import Proofs.Prime.PrimeExpEq
public import Proofs.General.LogLe35
public import Proofs.Weierstrass.WeierstrassValuationExpLt
public import Proofs.Weierstrass.WeierstrassMatrixPrime2
public import Proofs.Weierstrass.WeierstrassValuationPolyLt
public import Proofs.Weierstrass.WeierstrassMod12
public import Proofs.Prime.PrimeLt
public import Proofs.Weierstrass.WeierstrassMod9
public import Proofs.Weierstrass.WeierstrassPrimeCoprimeLe2
public import Proofs.Weierstrass.WeierstrassPolyMatrixEq3
public import Proofs.General.AuxEqLemmas32
public import Proofs.Weierstrass.WeierstrassPrimeExp

@[expose] public section

namespace AuxNs3019

theorem aux_sym_6614 (h : auxDef_9751) : auxDef_12976 :=
  aux_lem_13104 aux_lem_32533 aux_sym_9664 aux_lem_18857
    aux_lem_30825 aux_lem_25833 aux_lem_761
    aux_lem_33398 aux_lem_31900 aux_lem_28976
    aux_lem_22423 aux_lem_19917 aux_lem_13260
    aux_lem_31530 aux_lem_20235 aux_lem_30090
    aux_lem_9740 aux_lem_31497 aux_lem_28014
    (aux_lem_20572 aux_lem_32533.1 aux_lem_24634) h

theorem aux_lem_31444 (h : auxDef_9751) : logDef_22 :=
  aux_lem_17514 (aux_sym_6614 h)

theorem aux_lem_20367 (h : auxDef_9751) : auxDef_7808 :=
  aux_lem_26911 aux_lem_32533 aux_sym_9664 aux_lem_18857
    aux_lem_30825 aux_lem_25833 aux_lem_761
    aux_lem_33398 aux_lem_31900 aux_lem_28976
    aux_lem_22423 aux_lem_19917 aux_lem_13260
    aux_lem_31530 aux_lem_20235 aux_lem_30090
    aux_lem_9740 aux_lem_31497 aux_lem_19007
    aux_lem_6661 aux_lem_8496 aux_lem_22603 h

theorem aux_sym_10386 (h : auxDef_9751) : finsetCardDef_36 :=
  aux_lem_30275 aux_sym_9664 (aux_lem_20367 h)

theorem aux_lem_4553 (h : auxDef_9751) (hL : logDef_65) :
    finrankFinsetCardDef :=
  aux_lem_29834 hL (aux_sym_6614 h)
    (aux_lem_13260 aux_lem_32533.1 aux_sym_9664 aux_lem_18857
      aux_lem_30825)
    aux_lem_32533.2.2.1 aux_lem_32533.2.1 (aux_sym_10386 h)

theorem aux_lem_30960 (hM : weierstrassDef_67) (h : auxDef_9751) :
    weierstrassLogDef_3 :=
  aux_lem_16740 (aux_sym_6614 h)
    (aux_lem_18599 hM aux_lem_4849) aux_lem_32533
    aux_lem_32404

end AuxNs3019
