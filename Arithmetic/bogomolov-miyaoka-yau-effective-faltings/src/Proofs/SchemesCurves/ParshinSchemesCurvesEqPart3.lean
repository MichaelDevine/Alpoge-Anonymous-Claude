import Proofs.SchemesCurves.ParshinSchemesCurvesEq
import Proofs.CoreArithmetic.LocCoreArithmeticEqPart8
import Proofs.ArtinGalois.ArtinGaloisNs1314ArtinGalois2746
import Proofs.CoreArithmetic.WittSubspaceNs2CoreArithmeticEqPart3
import Proofs.SchemesCurves.SchemeSchemeEq338
import Proofs.CoreArithmetic.ArtinGaloisNs1314CoreArithmeticEq
import Proofs.WittSubspace.WittSubspaceLawsNs2PrimeSpectrumIdeal
import Proofs.AbelianHeights.FewOptimalAbelianHeights478

namespace Arithmetic2.Parshin

open WittSubspaceNs2 WittSubspaceNs958

theorem schemes_curves_eq_lem_1492 : LinearRecurrenceNs8.CoreArithmeticNs134 :=
  LinearRecurrenceNs8.witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_linear_eq_lem_7804.val_fld_1726 matrix_linear_eq_lem_7804.val_fld_880 (schemes_curves_eq_lem_1644.witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_linear_eq_lem_7804) prime_abs_eq_lem
    (ArtinGaloisNs214.ArtinGaloisNs52.done matrix_linear_eq_lem_7804.val_fld_1726 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem matrix_linear_eq_lem_7804.val_fld_880)

theorem schemes_curves_eq_lem_3588 : CoreArithmeticNs48.CoreArithmeticNs134 := CoreArithmeticNs48.witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem matrix_linear_eq_lem_7804.val_fld_4818 (schemes_curves_eq_lem_1644.witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_linear_eq_lem_7804)

theorem schemes_curves_eq_lem_822 (s : MatrixLinearNs1334.LinIndepProdStruct) : IsCoreArithmeticEqZeroPred14 :=
  ArtinGaloisNs2.ArtinGaloisNs1314.done matrix_linear_eq_lem_7804 (CoreArithmeticNs12.done matrix_linear_eq_lem_7804) s schemes_curves_eq_lem_3954.1 schemes_curves_eq_lem_3954.2.1 schemes_curves_eq_lem_3954.2.2

theorem schemes_curves_eq_lem_1204 (f : IsCoreArithmeticEqZeroPred14) (d : IsDerivSumExistsPred4) : IsFinPlaceFinrankExistsPred10 :=
  have v := schemes_curves_eq_lem_1644.witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_linear_eq_lem_7804
  core_arithmetic_eq_lem_7124 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem v d (Data2.ArtinGaloisNs1314.done matrix_linear_eq_lem_7804 (CoreArithmeticNs3662.Variants.done CoreArithmeticNs3662.disjointDef).2.2.1 v prime_abs_eq_lem schemes_curves_eq_lem_1492
    schemes_curves_eq_lem_3588 (Loc.core_arithmetic_eq_lem_14004 (Loc.core_arithmetic_eq_lem_14920 matrix_linear_eq_lem_7804 (CoreArithmeticNs12.done matrix_linear_eq_lem_7804) v)) f)

open Data2 in
theorem schemes_curves_eq_lem_2522 : Data2.IsArtinGaloisExistsPred464 :=
  have v := schemes_curves_eq_lem_1644.witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_linear_eq_lem_7804
  have re := polynomial_rings_eq_lem_5158 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem v.coreArithmeticDef_992
  have core_arithmetic_eq_lem_16174 := artin_galois_eq_lem_6378 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem v.val_fld_5240 re (artin_galois_eq_lem_1516 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem v re)
    (artin_galois_eq_lem_7402 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem v v.val_fld_5476 (artin_galois_lt_lem_44 v.poly) re)
  have en := artin_galois_eq_lem_3558 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem v.coreArithmeticDef_992
  have mvpoly_poly_ideal_mem_lem_34 := witt_subspace_eq_lem_3100 v.val_fld_5240 prime_abs_eq_lem
  have matrixLinearDef_1624 := artin_galois_le_lem_1310 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem v.coreArithmeticDef_992 schemes_curves_eq_lem_1492.polynomial_rings_eq_lem_4394
  artin_galois_eq_lem_4858 prime_abs_eq_lem schemes_curves_eq_lem_1492.polynomial_rings_eq_lem_4394 core_arithmetic_eq_lem_16174 en mvpoly_poly_ideal_mem_lem_34 (log_le_lem_1018 prime_abs_eq_lem mvpoly_poly_ideal_mem_lem_34) matrixLinearDef_1624
    (coreArithmeticDef_2498 schemes_curves_eq_lem_1492 schemes_curves_eq_lem_3588 en (artin_galois_eq_lem_212 schemes_curves_eq_lem_1492 (artin_galois_eq_lem_3088 schemes_curves_eq_lem_1492)) matrixLinearDef_1624)

open WittSubspaceLawsNs2 in
theorem schemes_curves_eq_lem_840 (g : WittSubspaceLawsNs2.PolynomialRingsStruct232) (p : ∀ g, 2 ≤ g → SmoothCurve.IsMvpolyPolyFinrankExistsPred72 g) (b : IsFinPlaceFinrankExistsPred10) : WittSubspaceLawsNs2.IsPrimeSpectrumIdealNormIdealExistsPred32 :=
  have tr := ArtinGaloisNs1892 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.val g.val_fld_4736.eq artin_galois_eq_lem_1092
  have lo := WittSubspaceNs162 g.place (ArtinGaloisNs2046 g.val g.val_fld_4332 tr)
    (ConvexMeasureNs1114 g.val (artin_galois_eq_lem_4586 g.val tr (ArtinGaloisNs856 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.val) artin_galois_lt_lem_200) ConvexMeasureNs938) ArtinGaloisNs1560 (WittSubspaceNs762 g.place)
    (ArtinGaloisNs550 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.val_fld_4736.eq (MatrixLinearOrdNs g.polynomial_rings_mem_of_has_deriv_deriv_lem g.val) artin_galois_eq_lem_2956)
  have polynomial_rings_mem_lem_312 := ArtinGaloisNs886 g.scheme_eq_lem_210
  have IsMatrixLinearExistsPred212 := SchemesCurvesNs336 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.place g.scheme_eq_lem_210 g.val_fld_6100 g.galois_finrank_exists_lem_2 g.val_fld_5086 g.val_fld_4454 g.val_fld_5466 g.val_fld_6662 polynomial_rings_mem_lem_312
  have ex := ArtinGaloisNs2360 g.scheme_eq_lem_210 g.place
  exp_le_lem_2 g.place g.scheme_eq_lem_232 (artin_galois_eq_lem_872 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.scheme_eq_lem_210 g.val_fld_6100 g.val_fld_3984 polynomial_rings_mem_lem_312) IsMatrixLinearExistsPred212
    (SchemesCurvesNs60 g.scheme_eq_lem_210 g.val_fld_6100 g.galois_finrank_exists_lem_2 g.val_fld_4454 g.val_fld_5400 g.tower) (Scheme.scheme_eq_lem_338 g.scheme_eq_lem_210 g.polynomial_rings_mem_of_has_deriv_deriv_lem) ex
    (ArtinGaloisNs884 g.change g.place lo IsMatrixLinearExistsPred212 ex) schemes_curves_eq_lem_2522 p b

theorem schemes_curves_prop_of_scheme_lem_358 (k : Scheme.SchemesCurvesStruct36) (w : SmoothCurve.SchemesCurvesStruct40) (p : ∀ g, 2 ≤ g → SmoothCurve.IsMvpolyPolyFinrankExistsPred72 g)
    (s : MatrixLinearNs1334.LinIndepProdStruct) (d : IsDerivSumExistsPred4) : IsPrimeSpectrumFinrankValExistsPred2 ∧ IsPrimeSpectrumIdealNormIdealExistsPred8 :=
  have m := schemes_curves_eq_lem_840 (core_arithmetic_eq_lem_136 k w) p (schemes_curves_eq_lem_1204 (schemes_curves_eq_lem_822 s) d)
  ⟨WittSubspaceLawsNs2.core_arithmetic_eq_lem_374 m, WittSubspaceLawsNs2.abelian_heights_eq_lem_572 m (matrix_linear_ne_zero_lem_578 k w)⟩

end Arithmetic2.Parshin
