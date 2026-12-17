module
public import Proofs.General.AuxLemmas1096
public import Proofs.General.AuxLemmas115
public import Proofs.Norm.NormLogLe
public import Proofs.Weierstrass.WeierstrassMatrixTendstoEq
public import Proofs.MvPolynomial.MvpolyMatrixDet162
public import Proofs.Weierstrass.WeierstrassDetPrimeEq
public import Proofs.Prime.PrimeCoprimeLogEq2
public import Proofs.Weierstrass.WeierstrassPrimeFinset
public import Proofs.Weierstrass.WeierstrassMatrixExp
public import Proofs.Finset.FinsetCardLe10
public import Proofs.General.AuxLeLemmas119
public import Proofs.Weierstrass.WeierstrassPrimeFinset2
public import Proofs.General.AuxEqLemmas29
public import Proofs.Weierstrass.WeierstrassPolyMatrixEq2
public import Proofs.Weierstrass.WeierstrassFinrankLinearMapLt
public import Proofs.General.LogLe22
public import Proofs.Weierstrass.WeierstrassPrimeCoprimeLe
public import Proofs.Weierstrass.WeierstrassTendstoNhdsLe
public import Proofs.Computability.Computable105
public import Proofs.Finset.FinsetLt2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_24714 : auxDef_10409 :=
  aux_lem_2276 aux_lem_33243 aux_lem_12487

theorem aux_sym_1067 : auxDef_5999 :=
  aux_sym_5922 aux_lem_33243 aux_lem_12487
    aux_lem_19079 aux_lem_1552 aux_lem_20631
    aux_lem_10171 aux_lem_26804 aux_lem_14617
    aux_lem_27606

theorem aux_lem_31314 : auxDef_8120 :=
  fun K hK ↦ aux_sym_3371 _ (aux_sym_1067 K hK)

theorem aux_sym_2819 : auxDef_5896 :=
  aux_lem_12970 aux_lem_33243 aux_lem_12487
    aux_lem_19079 aux_lem_1552 aux_lem_20631
    aux_lem_26804 aux_lem_21606 aux_lem_10366

theorem aux_lem_2132 : auxDef_639 :=
  fun K hK ↦ aux_sym_4712 _ aux_sym_9664 (aux_sym_2819 K hK)

theorem aux_lem_25939 : auxDef_6113 := fun K c hK hc ↦
  aux_lem_14584 c (auxDef_7795 K) (auxDef_3712 K) hc (aux_sym_1067 K hK)
    aux_lem_24714 aux_lem_32533.2.2.1 aux_lem_32533.2.1
    (aux_lem_2132 K hK)

theorem aux_lem_3069 : auxDef_13126 := fun K hK ↦
  aux_lem_22377 _ (aux_sym_1067 K hK)
    (aux_lem_23578 aux_sym_1092 aux_lem_4849)
    aux_lem_32533 aux_lem_32404

theorem aux_lem_29078 (K : ℕ → ℕ) (hK : ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) :
    auxDef_8933 (auxDef_9936 (auxDef_11543 K 1)) :=
  aux_sym_1067 _ (aux_lem_3691 _ (aux_lem_12240 K hK))

theorem aux_lem_21508 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) :
    logDef_95 (auxDef_647 (auxDef_11543 K 1)) :=
  aux_lem_31314 _ (aux_lem_3691 _ (aux_lem_12240 K hK))

theorem aux_lem_26528 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) :
    auxDef_555 (auxDef_7240 (auxDef_11543 K 1)) :=
  aux_sym_2819 _ (aux_lem_3691 _ (aux_lem_12240 K hK))

theorem aux_lem_29493 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) :
    finsetCardDef_10 (auxDef_3712 (auxDef_11543 K 1)) :=
  aux_lem_2132 _ (aux_lem_3691 _ (aux_lem_12240 K hK))

theorem aux_lem_9286 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : auxDef_2528 c) :
    finrankFinsetCardDef_3 (auxDef_13892 (auxDef_11543 K 1) c) :=
  aux_lem_25939 _ c (aux_lem_3691 _ (aux_lem_12240 K hK)) hc

theorem aux_lem_28429 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) :
    weierstrassLogDef (auxDef_6442 (auxDef_11543 K 1)) :=
  aux_lem_3069 _ (aux_lem_3691 _ (aux_lem_12240 K hK))

end AuxNs3019
