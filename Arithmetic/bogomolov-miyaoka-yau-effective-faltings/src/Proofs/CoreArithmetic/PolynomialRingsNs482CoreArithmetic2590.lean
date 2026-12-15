import Proofs.CoreArithmetic.PolynomialRingsNs50CoreArithmetic2590
import Proofs.WittSubspace.MatrixLinearNs110WittSubspaceIff
import Proofs.ArtinGalois.MatrixLinearNs110IdealNormIdeal
import Proofs.WittSubspace.PolynomialRingsNs482WittSubspaceEq
import Proofs.ConvexMeasure.PolynomialRingsNs482MvpolyPolyEq
import Proofs.CoreArithmetic.PolynomialRingsNs482CoreArithmeticEq
import Proofs.MatrixLinear.PolynomialRingsNs482DomainSubmoduleEq144
import Proofs.PolynomialRings.PolynomialRingsNs482MatrixLinearMem
import Proofs.PolynomialRings.PolynomialRingsNs482SchemesCurvesEq
import Proofs.MatrixLinear.PolynomialRingsNs482SubmoduleMem316
import Proofs.PolynomialRings.PolynomialRingsNs482MvpolyPolySupp
import Proofs.PolynomialRings.PolynomialRingsNs482PolynomialRingsMem
import Proofs.PolynomialRings.PolynomialRingsNs482TotDegEq
import Proofs.ArtinGalois.PolynomialRingsNs482PolynomialRingsEq
import Proofs.CoreArithmetic.PolynomialRingsNs482CoprimeEq36
import Proofs.MatrixLinear.PolynomialRingsNs482SubmoduleEqZero
import Proofs.MatrixLinear.PolynomialRingsNs482DerivExistsMvpoly
import Proofs.WittSubspace.PolynomialRingsNs482WittSubspaceEqPart2
import Proofs.MatrixLinear.PolynomialRingsNs482MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs482DerivSumEq
import Proofs.MatrixLinear.PolynomialRingsNs482IdealMem44
import Proofs.PolynomialRings.PolynomialRingsNs482PolynomialRingsNs630
import Proofs.MatrixLinear.PolynomialRingsNs482ArtinGaloisMem
import Proofs.AbelianHeights.PolynomialRingsNs482AbelianHeights554

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 where
  polynomialRingsDef_800 := mvpoly_poly_exists_lem_106
  weighted_homog_eq_lem_30 := matrix_linear_eq_lem_9588
  discriminant := polynomial_rings_eq_lem_752
  det_ne_zero_lem_178 := PolynomialRingsNs630
  val_fld_4200 := polynomial_rings_le_lem_514
  nodal := artin_galois_exists_lem_902
  val_fld_1716 := polynomial_rings_eq_lem_6108
  measurable_det_deriv_subset_lem := core_arithmetic_eq_lem_11560
  val_fld_3618 := polynomial_rings_eq_lem_1666
  val_fld_926 := core_arithmetic_eq_lem_24556
  position := polynomial_rings_eq_lem_2308
  kernel := polynomial_rings_eq_lem_4008
  cech := matrix_linear_eq_lem_12348
  val_fld_38 := matrix_linear_eq_lem_13266
  val_fld_716 := matrix_linear_eq_lem_6848
  val_fld_1270 := coprime_eq_lem_36
  schemes_curves_eq_lem_654 := matrix_linear_mem_lem_1528
  core_arithmetic_eq_lem_4054 := witt_subspace_eq_lem_1938
  pointed := matrix_linear_eq_lem_4004
  val_fld_4860 := witt_subspace_eq_lem_3370
  core_arithmetic_eq_lem_2052 := abelian_heights_eq_lem_1902

theorem core_arithmetic_prop_lem_22 : CombinatoricsGraphNs18 ∧ SchemesCurvesNs12 ∧ IsWittSubspaceLePred24 ∧ CoreArithmeticNs3310 ∧ IsCoreArithmeticIffPred34 := by
  have polynomialRingsDef_800 : ArtinGaloisNs1256 := mvpoly_poly_exists_lem_106
  have weighted_homog_eq_lem_30 : IdealMatrixDetStruct := matrix_linear_eq_lem_9588
  have discriminant : CombinatoricsGraphNs18 := polynomial_rings_eq_lem_752 polynomialRingsDef_800 weighted_homog_eq_lem_30
  have det_ne_zero_lem_178 : PolynomialRingsNs1300 := PolynomialRingsNs630
  have val_fld_4200 : IsMvpolyPolyLogHeightExistsPred48 := polynomial_rings_le_lem_514 det_ne_zero_lem_178
  have nodal : ArtinGaloisNs3152 := artin_galois_exists_lem_902 det_ne_zero_lem_178
  have val_fld_1716 : PolynomialRingsNs2032 := polynomial_rings_eq_lem_6108 det_ne_zero_lem_178
  have measurable_det_deriv_subset_lem : ConvexMeasureNs706 := core_arithmetic_eq_lem_11560 polynomialRingsDef_800
  have val_fld_3618 : CoreArithmeticNs2700 := polynomial_rings_eq_lem_1666 polynomialRingsDef_800 measurable_det_deriv_subset_lem
  have val_fld_926 : PolynomialRingsNs634 := core_arithmetic_eq_lem_24556 Genus.PolynomialRingsNs50.card_le_lem_4
  have position : IsIdealLinIndepSubmoduleExistsPred := polynomial_rings_eq_lem_2308 val_fld_926
  have kernel : IsMvpolyPolySumExistsPred2 := polynomial_rings_eq_lem_4008 polynomialRingsDef_800
  have cech : MatrixLinearNs8 := matrix_linear_eq_lem_12348 val_fld_926 kernel
  have val_fld_38 : PlaneModel := matrix_linear_eq_lem_13266 Genus.PolynomialRingsNs50.card_le_lem_4 cech
  have val_fld_716 : IsWittSubspaceExistsPred34 := matrix_linear_eq_lem_6848
    Genus.PolynomialRingsNs50.card_le_lem_4 val_fld_926 kernel val_fld_38
  have val_fld_1270 : MatrixLinearNs148 := coprime_eq_lem_36 Genus.PolynomialRingsNs50.card_le_lem_4
  have schemes_curves_eq_lem_654 : IsPrimeEqPred128 := matrix_linear_mem_lem_1528 Genus.PolynomialRingsNs50.card_le_lem_4 val_fld_1270
  have core_arithmetic_eq_lem_4054 : IsCoreArithmeticIffPred34 := witt_subspace_eq_lem_1938 Genus.PolynomialRingsNs50.card_le_lem_4 schemes_curves_eq_lem_654
  have pointed : SchemesCurvesNs12 := matrix_linear_eq_lem_4004
    Genus.PolynomialRingsNs50.card_le_lem_4 val_fld_926 position val_fld_38 val_fld_716 val_fld_1270 schemes_curves_eq_lem_654
  have val_fld_4860 : IsWittSubspaceLePred24 := witt_subspace_eq_lem_3370
    MatrixLinearNs110.WittSubspaceNs592 MatrixLinearNs110.artin_galois_eq_lem_5076 discriminant val_fld_4200 nodal val_fld_1716 val_fld_3618
    pointed
  have core_arithmetic_eq_lem_2052 : CoreArithmeticNs3310 := abelian_heights_eq_lem_1902 val_fld_4860
  exact ⟨discriminant, pointed, val_fld_4860, core_arithmetic_eq_lem_2052, core_arithmetic_eq_lem_4054⟩

end Arithmetic2.MilnorWood.PolynomialRingsNs482
