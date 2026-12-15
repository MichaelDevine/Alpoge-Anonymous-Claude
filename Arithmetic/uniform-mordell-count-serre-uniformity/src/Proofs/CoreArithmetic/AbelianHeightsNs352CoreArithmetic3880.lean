module

public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart41
public import Proofs.CoreArithmetic.AbelianHeightsNs352CoreArithmetic3882
public import Proofs.AbelianHeights.AbelianHeightsNs352AbelianHeightsExists
public import Proofs.CoreArithmetic.AbelianHeightsNs352LinearRecurrenceEq
public import Proofs.AbelianHeights.AbelianHeightsNs352AbelianHeightsEqPart6
public import Proofs.CombinatoricsGraph.AbelianHeightsNs352CardSumLe
public import Proofs.CoreArithmetic.AbelianHeightsNs352CoreArithmeticLe
public import Proofs.AbelianHeights.AbelianHeightsNs352NormLe184
public import Proofs.AbelianHeights.AbelianHeightsNs352LogHeightLe
public import Proofs.CoreArithmetic.AbelianHeightsNs352NormLtPred8
public import Proofs.AbelianHeights.AbelianHeightsNs352IffPrimeSpectrum
public import Proofs.AbelianHeights.AbelianHeightsNs352AbelianHeightsEq
public import Proofs.AbelianHeights.AbelianHeightsNs352IffPrimeSpectrumPart2
public import Proofs.AbelianHeights.AbelianHeightsNs352LePrimeSpectrum
public import Proofs.AbelianHeights.AbelianHeightsNs352AbelianHeightsEqPart4
public import Proofs.AbelianHeights.AbelianHeightsNs352IdealNormIdeal
public import Proofs.AbelianHeights.AbelianHeightsNs352AbelianHeightsEqPart3
public import Proofs.AbelianHeights.AbelianHeightsNs352Abs282
public import Proofs.AbelianHeights.AbelianHeightsNs352AbelianHeightsEqPart2
public import Proofs.AbelianHeights.AbelianHeightsNs352AbelianHeightsEqPart7

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open AbcStatement

theorem core_arithmetic_prop_lem_3880 (hu : IsAbelianHeightsExistsPred252) (hf : IsAbelianHeightsExistsPred152) (hs : IsNormNeZeroPred2) :
    PrimeProdZmodStruct :=
  have hg := core_arithmetic_eq_lem_22554 hf
  have hn := core_arithmetic_eq_lem_5232 hf
  prime_eq_lem_8 abelian_heights_eq_lem_3224
    (abelian_heights_eq_lem_2376 polynomial_rings_eq_lem_3828) core_arithmetic_eq_lem_24924
    (abelian_heights_eq_lem_1646
      (abs_eq_lem_422 hu (abelian_heights_eq_lem_1572 hg hn matrix_linear_eq_lem_10250)
        core_arithmetic_eq_lem_15412 hs)
      (abelian_heights_eq_lem_838 hu hg hn matrix_linear_eq_lem_10074))

theorem core_arithmetic_prop_lem_3730 (hu : IsAbelianHeightsExistsPred252) (hf : IsAbelianHeightsExistsPred152)
    (hs : IsNormNeZeroPred2) : IsAbelianHeightsEqPred246 :=
  have ht := core_arithmetic_prop_lem_3880 hu hf hs
  have hb := abelian_heights_eq_lem_586 hu
    (abelian_heights_eq_lem_1572 (core_arithmetic_eq_lem_22554 hf) (core_arithmetic_eq_lem_5232 hf)
      matrix_linear_eq_lem_10250)
    (core_arithmetic_eq_lem_16860 core_arithmetic_eq_lem_3828) hs
  prime_eq_lem_110 abelian_heights_eq_lem_2798 artin_galois_eq_lem_9452 ht
    matrix_linear_eq_lem_7662 _
    (core_arithmetic_prop_lem_3882
      (galois_eq_lem_18 abelian_heights_eq_lem_3224 abelian_heights_eq_lem_324) core_arithmetic_eq_lem_968
      (abelian_heights_eq_lem_1094 abelian_heights_eq_lem_3224 _ hb)
      (abelian_heights_eq_lem_2664 prime_spectrum_fin_place_norm_ne_lem))
    (core_arithmetic_prop_lem_1340
      (abelian_heights_eq_lem_1538 abelian_heights_eq_lem_3224 artin_galois_eq_lem_2028 abs_mem_lem_210
        core_arithmetic_eq_lem_21928 ht)
      (abelian_heights_eq_lem_2620 prime_spectrum_fin_place_norm_ne_lem))

theorem core_arithmetic_prop_lem_1582 (hr : IsAbelianHeightsEqPred246) (A : ℕ → ℕ → ℕ)
    (hA : ∀ d, DiscrFinrankAbsStruct10 d (1 / 3600) (A d 3599)) :
    PrimeSpectrumDiscrFinrankStruct12 (abelianHeightsDef_706 A) ∧ IsArtinGaloisEqPred1404 (core_arithmetic_eq_lem_2766 A) ∧
      PrimeSpectrumFinrankStruct2 (abelianHeightsDef_682 A) ∧
      PrimeSpectrumFinrankNcardStruct (abelianHeightsDef_810 A) :=
  have hb := abelian_heights_eq_lem_1500 hr prime_spectrum_eq_lem_12 A hA
  have hh := abelian_heights_eq_lem_1102 A hb
  have he := core_arithmetic_eq_lem_9594 (abelian_heights_eq_lem_1616 prime_spectrum_fin_place_norm_ne_lem) hh
  ⟨hb, hh, he, core_arithmetic_eq_lem_16562 combinatorics_graph_eq_lem_1320 he⟩

theorem core_arithmetic_prop_lem_1606 (hu : IsAbelianHeightsExistsPred252) (hf : IsAbelianHeightsExistsPred152) (hs : IsNormNeZeroPred2)
    (hz : IsAbelianHeightsLtPred18) (hl : PrimeSpectrumValStruct20) (hp : PrimeSpectrumIdealNormIdealStruct12) (hj : AbelianHeightsStruct186) :
    IsAbelianHeightsEqPred780 := fun A hA =>
  core_arithmetic_prop_lem_1582 (core_arithmetic_prop_lem_3730 hu hf hs) A
    (core_arithmetic_prop_lem_712 hz hl hp hj hA)

theorem core_arithmetic_eq_lem_8522 (h : IsAbelianHeightsEqPred780) : IsAbelianHeightsEqPred1100 :=
  fun A hA =>
    have hs := abelian_heights_ne_zero_lem_280
      (abelian_heights_ne_zero_lem_394 abs_exists_lem_296) _ (h A hA).1
    ⟨hs, abelian_heights_eq_lem_2018 _ hs⟩

theorem core_arithmetic_prop_lem_700 (hu : IsAbelianHeightsExistsPred252) (hf : IsAbelianHeightsExistsPred152)
    (hs : IsNormNeZeroPred2) (hz : IsAbelianHeightsLtPred18) (hl : PrimeSpectrumValStruct20) (hp : PrimeSpectrumIdealNormIdealStruct12)
    (hj : AbelianHeightsStruct186) : IsAbelianHeightsEqPred1100 :=
  core_arithmetic_eq_lem_8522 (core_arithmetic_prop_lem_1606 hu hf hs hz hl hp hj)

theorem core_arithmetic_prop_lem_2878 (hu : IsAbelianHeightsExistsPred252) (hf : IsAbelianHeightsExistsPred152)
    (hs : IsNormNeZeroPred2) (hi : IsAbelianHeightsEqPred164) (hh : IsAbelianHeightsLePred30) (hm : IsAbelianHeightsNeZeroPred84)
    (hg : IsAbelianHeightsLePred20) : IsAbelianHeightsEqPred1158 := fun K hK =>
  abelian_heights_ne_zero_lem_154 abelian_heights_eq_lem_1382 (core_arithmetic_prop_lem_3730 hu hf hs) (K 82)
    (core_arithmetic_eq_zero_lem_424 hK 82) (core_arithmetic_prop_lem_1816 hi hh hm hg hK)

end Corollaries.AbelianHeightsNs352
