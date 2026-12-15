module
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic2218
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic2000
public import Proofs.WittSubspace.CorollariesWittSubspace34
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart18

@[expose] public section

namespace Corollaries

open AbcStatement

theorem core_arithmetic_eq_lem_3244 : DiscrFinrankPrimeStruct2 ∧ DiscrFinrankPrimeStruct6 :=
  core_arithmetic_prop_lem_2000 core_arithmetic_eq_lem_5480 polynomial_rings_eq_lem_6336 core_arithmetic_eq_lem_11260
    core_arithmetic_eq_lem_14680 core_arithmetic_eq_lem_25476 core_arithmetic_eq_lem_4080
    core_arithmetic_eq_lem_19700 core_arithmetic_eq_lem_25612 core_arithmetic_prop_lem_1950.2.2.2.2.2.1
    matrix_card_zmod_eq_lem core_arithmetic_eq_lem_20694.1 core_arithmetic_eq_lem_20694.2.1 core_arithmetic_eq_lem_20694.2.2.2.1 core_arithmetic_prop_lem_1950.2.1
    core_arithmetic_prop_lem_1950.2.2.1 core_arithmetic_prop_lem_1950.2.2.2.1 core_arithmetic_prop_lem_1950.2.2.2.2.1 core_arithmetic_eq_lem_19910
    abelian_heights_lt_lem_70 core_arithmetic_eq_lem_14704 core_arithmetic_eq_lem_7668 core_arithmetic_eq_lem_3544
    core_arithmetic_eq_lem_18008

theorem core_arithmetic_exists_lem_1076 : SchemesCurvesNs854 :=
  core_arithmetic_eq_lem_18008

theorem core_arithmetic_eq_lem_1388 : DiscrFinrankPrimeStruct2 :=
  core_arithmetic_eq_lem_3244.1

theorem core_arithmetic_eq_lem_21704 : DiscrFinrankPrimeStruct6 :=
  core_arithmetic_eq_lem_3244.2

theorem core_arithmetic_eq_lem_18388 : DiscrFinrankPrimeStruct10 :=
  abelian_heights_eq_lem_2110 (abelian_heights_lt_lem_146 core_arithmetic_eq_lem_21084)
    core_arithmetic_eq_lem_7366 core_arithmetic_eq_lem_1388

theorem core_arithmetic_eq_lem_7862 : DiscrFinrankPrimeStruct :=
  abelian_heights_eq_lem_1516 core_arithmetic_eq_lem_18388 core_arithmetic_eq_lem_21704
    core_arithmetic_eq_lem_19384 (abelian_heights_lt_lem_60 core_arithmetic_eq_lem_3550)
    core_arithmetic_eq_lem_22968 core_arithmetic_eq_lem_2560

theorem core_arithmetic_prop_lem_1442 : DiscrPrimeStruct6 → ∀ A : ℕ → ℕ, (∀ d, ArtinGaloisNs1958 d (1 / 100) (A d)) →
    DiscrFinrankPrimeStruct8 (wittSubspaceDef_34 A) ∧ IsPrimeNeZeroPred32 (wittSubspaceDef_34 A 1 1) :=
  discr_finrank_prime_ne_zero_lem core_arithmetic_eq_lem_18388

end Corollaries
