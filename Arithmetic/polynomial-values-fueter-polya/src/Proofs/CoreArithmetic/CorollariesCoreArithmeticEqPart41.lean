module

public import Proofs.CoreArithmetic.CorollariesCoreArithmetic2028
public import Proofs.WittSubspace.CorollariesWittSubspace784
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNs512
public import Proofs.AbelianHeights.CorollariesAbelianHeights520
public import Proofs.AbelianHeights.CorollariesDeriv2
public import Proofs.AbelianHeights.CorollariesMatrixMatrix236Part2
public import Proofs.TorusFourier.CorollariesCircleNormEq172
public import Proofs.AbelianHeights.CorollariesAbsLe66
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart35
public import Proofs.AbelianHeights.CorollariesProdMemPrime
public import Proofs.AbelianHeights.CorollariesZmodIff18
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart7
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart45
public import Proofs.MatrixLinear.CorollariesMatrixLinearMem
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart50
public import Proofs.CoreArithmetic.CorollariesAbsLe2290
public import Proofs.AbelianHeights.CorollariesAbsMem210
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLtPart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart46
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart43
public import Proofs.AbelianHeights.CorollariesLogHeightLe
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart9
public import Proofs.AbelianHeights.CorollariesAbelianHeights438
public import Proofs.ArtinGalois.CorollariesArtinGaloisMemPart3
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNePart4
public import Proofs.AbelianHeights.CorollariesConvexMeasureEq
public import Proofs.CoreArithmetic.CorollariesNormLtPred8
public import Proofs.MatrixLinear.CorollariesMatrixLinear1208
public import Proofs.MatrixLinear.CorollariesMatrixLinear1200
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart31
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLtPart4
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart26
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart8
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphEq
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart5
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart12
public import Proofs.WittSubspace.CorollariesAbelianHeightsEq
public import Proofs.AbelianHeights.CorollariesAbelianHeightsMemPart3
public import Proofs.AbelianHeights.CorollariesIffPrimeSpectrum
public import Proofs.ArtinGalois.CorollariesArtinGaloisEq
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart27
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart10
public import Proofs.AbelianHeights.CorollariesIffPrimeSpectrumPart3
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart25
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart28
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart17
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart42
public import Proofs.ArtinGalois.CorollariesGaloisEq18
public import Proofs.AbelianHeights.CorollariesConvexMeasureEqPart2
public import Proofs.AbelianHeights.CorollariesIdealIffPrime
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart20
public import Proofs.AbelianHeights.CorollariesAbs282
public import Proofs.PolynomialRings.CorollariesPolynomialRings750
public import Proofs.AbelianHeights.CorollariesPrimeEq8
public import Proofs.AbelianHeights.CorollariesAbs40
public import Proofs.CoreArithmetic.CorollariesDerivLe22
public import Proofs.MatrixLinear.CorollariesZmodZmod28Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeights826
public import Proofs.AbelianHeights.CorollariesComplexAnalyticEq

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_5030 : AbelianHeightsStruct120 :=
  abs_le_lem_1846 (abelian_heights_eq_lem_346 abs_eq_lem_614)
    (abelian_heights_eq_lem_1984 abs_eq_lem_614) (abelian_heights_ne_zero_lem_344 abs_eq_lem_614)

theorem core_arithmetic_eq_lem_4356 : PrimeStruct144 :=
  abelian_heights_eq_lem_1910 core_arithmetic_eq_lem_5030 (combinatorics_graph_lt_lem_134 torus_fourier_lt_lem)

theorem core_arithmetic_eq_lem_968 : PrimeStruct52 :=
  abelian_heights_ne_zero_lem_284 prime_spectrum_ideal_le_lem_2 abelian_heights_eq_lem_3246
    (abelian_heights_eq_lem_974 (abelian_heights_eq_lem_1898 bij_abs_eq_lem_2)
      core_arithmetic_eq_lem_4356 abelian_heights_eq_lem_3246)

theorem core_arithmetic_eq_lem_21928 : PrimeSpectrumPrimeStruct4 :=
  abelian_heights_eq_lem_970 abelian_heights_eq_lem_3224 core_arithmetic_eq_lem_968

theorem core_arithmetic_eq_lem_22554 : IsAbelianHeightsEqPred376 := fun hf =>
  have ha := abelian_heights_eq_lem_2788 hf deriv_eq_lem_562 abelian_heights_mem_lem_138
  abelian_heights_eq_lem_1026 hf (abelian_heights_ne_zero_lem_292 hf (abelian_heights_eq_lem_2432 hf))
    (abelian_heights_ne_lem ha (deriv_eq_lem_58 deriv_eq_lem_562 ha))

theorem core_arithmetic_eq_lem_5232 : IsAbelianHeightsEqPred128 := fun hf =>
  have hh := abelian_heights_eq_lem_2432 hf
  have ho := abelian_heights_eq_lem_3070 hh deriv_eq_lem_562
  matrix_linear_eq_lem_4938 matrix_linear_eq_lem_6234
    (core_arithmetic_eq_lem_18118 core_arithmetic_eq_lem_1566 ho abelian_heights_mem_lem_138 matrix_linear_eq_lem_6234)
    (abelian_heights_eq_lem_2998 hf hh deriv_eq_lem_562 abelian_heights_mem_lem_138
      core_arithmetic_eq_lem_1566 ho)

theorem core_arithmetic_prop_lem_1402 (hu : IsAbelianHeightsExistsPred252) (hf : IsAbelianHeightsExistsPred152)
    (hs : IsNormNeZeroPred2) : IsPrimeExistsPred88 :=
  have hg := core_arithmetic_eq_lem_22554 hf
  have hn := core_arithmetic_eq_lem_5232 hf
  have hb := abs_eq_lem_422 hu (abelian_heights_eq_lem_1572 hg hn matrix_linear_eq_lem_10250)
    core_arithmetic_eq_lem_15412 hs
  have hc := abelian_heights_eq_lem_1646 hb
    (abelian_heights_eq_lem_838 hu hg hn matrix_linear_eq_lem_10074)
  have ht := prime_eq_lem_8 abelian_heights_eq_lem_3224
    (abelian_heights_eq_lem_2376 polynomial_rings_eq_lem_3828) core_arithmetic_eq_lem_24924 hc
  abelian_heights_eq_lem_1714 abelian_heights_eq_lem_2798 artin_galois_eq_lem_9452 ht
    matrix_linear_eq_lem_7662
    (core_arithmetic_prop_lem_2028 (galois_eq_lem_18 abelian_heights_eq_lem_3224 abelian_heights_eq_lem_324)
      core_arithmetic_eq_lem_968 (abelian_heights_eq_lem_986 abelian_heights_eq_lem_3224 hb)
      (abs_eq_lem_1394 prime_spectrum_fin_place_norm_ne_lem))
    (core_arithmetic_eq_lem_10930
      (abelian_heights_eq_lem_1538 abelian_heights_eq_lem_3224 artin_galois_eq_lem_2028 abs_mem_lem_210
        core_arithmetic_eq_lem_21928 ht)
      (abelian_heights_eq_lem_1148 prime_spectrum_fin_place_norm_ne_lem))

theorem core_arithmetic_prop_lem_3094 (hu : IsAbelianHeightsExistsPred252) (hf : IsAbelianHeightsExistsPred152) (hs : IsNormNeZeroPred2)
    (hj : IsAbelianHeightsEqPred340) : IsAbelianHeightsEqPred1136 := fun h =>
  abelian_heights_eq_lem_1146 (core_arithmetic_prop_lem_1402 hu hf hs) prime_spectrum_eq_lem_12 (hj h)

theorem core_arithmetic_eq_lem_11404 : IsAbelianHeightsEqPred70 :=
  abelian_heights_eq_lem_1476 abelian_heights_eq_lem_1382

theorem core_arithmetic_prop_lem_3254 (hu : IsAbelianHeightsExistsPred252) (hf : IsAbelianHeightsExistsPred152)
    (hs : IsNormNeZeroPred2) (hz : IsAbelianHeightsEqPred788) : IsAbelianHeightsEqPred194 := fun h =>
  core_arithmetic_eq_lem_11404 (core_arithmetic_prop_lem_1402 hu hf hs) (hz h)

end Corollaries
