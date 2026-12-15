module
public import Proofs.AbelianHeights.CorollariesMainEqPrimeSpectrum
public import Proofs.AbelianHeights.CorollariesAlgebraAbs580
public import Proofs.AbelianHeights.CorollariesSlopeAbelianHeights32
public import Proofs.ArtinGalois.CorollariesArtinGaloisLe
public import Proofs.WittSubspace.CorollariesConvexMeasure242
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart56
public import Proofs.AbelianHeights.CorollariesNormExists226
public import Proofs.WittSubspace.CorollariesWittSubspaceEqPart4
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart41
public import Proofs.CoreArithmetic.AbelianHeightsNs352CoreArithmeticEq
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq
public import Proofs.ZetaLSeries.CorollariesZetaLseriesEq

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_20474 : PrimeSpectrumGaloisIdealStruct6 :=
  abelian_heights_eq_lem_3102 abelian_heights_eq_lem_2556 abelian_heights_eq_lem_174
    artin_galois_eq_lem_9558

theorem core_arithmetic_eq_lem_20804 : PrimeStruct140 :=
  witt_subspace_eq_lem_2908
    (abelian_heights_eq_lem_1946 zeta_lseries_eq_lem_36 (core_arithmetic_eq_lem_22554 deriv_eq_lem_500)
      (core_arithmetic_eq_lem_5232 deriv_eq_lem_500))
    (abelian_heights_eq_lem_2572 zeta_lseries_eq_lem_36
      (core_arithmetic_eq_lem_22554 deriv_eq_lem_500) AbelianHeightsNs352.core_arithmetic_eq_lem_24286)
    witt_subspace_eq_lem_870

end Corollaries
