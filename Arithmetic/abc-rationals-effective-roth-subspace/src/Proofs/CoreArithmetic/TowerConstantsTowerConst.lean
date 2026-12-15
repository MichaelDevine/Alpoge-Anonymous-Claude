import Proofs.PolynomialRings.PolynomialRingsNs1910DerivCoeffNe
import Proofs.MatrixLinear.MatrixLinearSystemNs2SystemMvpolyPolyEq
import Proofs.WittSubspace.WittSubspaceNs732PadicNormPadic
import Proofs.AbelianHeights.AbelianHeightsNs400LogHeightLog
import Proofs.AbelianHeights.AbelianHeightsNs370CoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearNs2516AbsLePred82
import Proofs.WittSubspace.WittSubspaceNs954MvpolyPolyAbs
import Proofs.PolynomialRings.PolynomialRingsNs1174PolynomialRingsEq
import Proofs.WittSubspace.TowerConstantsWittSubspaceEq
import Proofs.PolynomialRings.TowerConstantsPolynomialRingsEq
import Proofs.AbelianHeights.AbelianHeightsNs34AbsLe268
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs416AbsLe50
import Proofs.PolynomialRings.TowerConstantsAbsLe2242
import Proofs.PolynomialRings.PolynomialRingsNs1254MvpolyPolyCoeff
import Proofs.PolynomialRings.PolynomialRingsNs1314CardLeMatrix
import Proofs.WittSubspace.WittSubspaceNs968SumZmodEq
import Proofs.LinearRecurrence.TowerConstantsMvpolyPolySum
import Proofs.CombinatoricsGraph.TowerConstantsCoreArithmeticLePart2
import Proofs.ArtinGalois.ArtinGaloisNs2260AbsLe2044
import Proofs.CoreArithmetic.CoreArithmeticNs3706AbsLe50
import Proofs.PolynomialRings.ArtinGaloisNs1054IdealDiscrPrime
import Proofs.WittSubspace.PolynomialRingsDerivativFinPlaceIdeal
import Proofs.PolynomialRings.CountingFieldsBoundsWittSubspaceMvpoly
import Proofs.PolynomialRings.CountingFieldsBoundsDerivSumEq
import Proofs.CombinatoricsGraph.CountingFieldsBoundsCombinatoricsGraphEq
import Proofs.WittSubspace.CountingFieldsBoundsAlgebraWittSubspaceEq
import Proofs.WittSubspace.CountingFieldsBoundsSchemesCurvesEq
import Proofs.PolynomialRings.CountingFieldsBoundsCombinatoricsGraph18
import Proofs.PolynomialRings.CountingFieldsBoundsGeneric
import Proofs.PolynomialRings.CountingFieldsBoundsArtinGaloisEq
import Proofs.CombinatoricsGraph.CountingFieldsBoundsCoreArithmeticLe
import Proofs.MatrixLinear.CountingFieldsBoundsDegProdLt
import Proofs.LinearRecurrence.CountingFieldsBoundsLinearRecurrenceEq
import Proofs.CombinatoricsGraph.CountingFieldsBoundsIntegralAt
import Proofs.CoreArithmetic.CountingFieldsBoundsLogCardSum
import Proofs.LinearRecurrence.WittSubspaceNs38LinearRecurrenceEq
import Proofs.MatrixLinear.CountingFieldsBoundsPadicNormPrimePart2
import Proofs.ArtinGalois.CountingFieldsBoundsArtinGaloisEq
import Proofs.CombinatoricsGraph.CountingFieldsBoundsMvpolyPolyCoeff
import Proofs.MatrixLinear.CountingFieldsBoundsPadicNormPrime
import Proofs.WittSubspace.WittSubspaceNs360LogSuppSumPart2
import Proofs.WittSubspace.WittSubspaceNs912IdealEqFinPart2
import Proofs.WittSubspace.WittSubspaceNs58IdealEq160Part2

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm

def towerConst (g : ℕ) : ℕ := AbcStatement.tower 6 ((g + 2) ^ 27)

theorem abs_le_lem_1678 (h : ℕ) : Primrec (AbcStatement.tower h) := by
  induction h with
  | zero => exact Primrec.id
  | succ h ih => exact WittSubspaceNs38.linear_recurrence_eq_lem_46.comp (Primrec.const 2) ih

theorem computable_eq_lem_782 : Computable towerConst :=
  ((abs_le_lem_1678 6).comp (WittSubspaceNs38.linear_recurrence_eq_lem_46.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 27))).to_comp

theorem matrix_linear_prop_of_matrix_lem_232 : PolynomialRingsNs1930.AbelianHeightsNs338.IsMatrixLePred4 := by
  rintro σ ι ι' _ _ f x V G G' hG ⟨S, o, o', h₀, h₁, h₂⟩
  refine ⟨S, o, o', h₀, hG.trans h₁, fun C hC => ⟨fun q hq => (h₂ C hC).1 q fun a => ?_,
    fun h => (h₂ C hC).2 fun a l => h a (f l)⟩⟩
  obtain ⟨c, hc, hl⟩ := hq a
  exact ⟨c, hc, fun l => hl (f l)⟩

open MatrixLinearNs188 in
theorem core_arithmetic_eq_lem_13762 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs518) : CoreArithmeticStruct526 :=
  ⟨witt_subspace_eq_of_mvpoly_poly_lem_350, WittSubspaceNs430.WittSubspaceNs58.prime_spectrum_fin_place_ideal_eq_lem_6, WittSubspaceNs430.TensorLiouvilleTellNs.IsFinPlaceIdealAbsExistsPred,
    ArtinGaloisNs1054.witt_subspace_ne_zero_lem_90, ArtinGaloisNs1054.discr_dvd_lem_4,
    CountingFieldsBounds.artin_galois_eq_lem_6978, CountingFieldsBounds.coeff_eq_lem_758,
    CountingFieldsBounds.matrix_linear_eq_zero_lem_872 WittSubspaceNs430.WittSubspaceNs58.prime_spectrum_fin_place_ideal_eq_lem_6 WittSubspaceNs430.MatrixLinearNs12.prime_abs_eq_lem
      CountingFieldsBounds.submodule_eq_lem_228,
    ⟨core_arithmetic_eq_lem_18030, polynomial_rings_eq_lem_3188, combinatoricsGraphDef_376, mvpoly_poly_eq_lem_2372, mvpolyPolyNormDef, abs_eq_lem_802,
      combinatorics_graph_le_lem_668, matrix_linear_eq_lem_930, linear_recurrence_eq_lem_92, polynomial_rings_eq_lem_2302, polynomial_rings_eq_lem_3200, polynomial_rings_eq_lem_6018,
      poly_eq_lem_140, witt_subspace_eq_lem_1546⟩,
    matrix_linear_prop_of_matrix_lem_232⟩

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 :=
  ⟨abs_eq_lem_1036, matrix_linear_eq_lem_6488, fin_place_eq_lem_42, IsCoeffNatDegLePred16, log_le_lem_820, matrix_linear_exists_lem_1186, witt_subspace_le_lem_1186,
    polynomial_rings_eq_lem_1394, witt_subspace_eq_lem_3240, card_eq_lem_74, abelian_heights_le_lem_536, abs_eq_zero_lem_164, polynomial_rings_eq_lem_1630,
    mvpoly_poly_le_lem_324, mvpoly_poly_le_lem_184, poly_eq_lem_258, linear_recurrence_eq_lem_564, combinatorics_graph_eq_lem_738,
    discr_finrank_prime_eq_zero_lem_2, core_arithmetic_eq_lem_4372⟩

theorem core_arithmetic_eq_lem_22120 (convexMeasureDef_208 : PolynomialRingsNs1930.AbelianHeightsNs338.SumStruct158) : IsArtinGaloisExistsPred234 :=
  matrix_linear_exists_lem_1186 abs_eq_lem_1036 (log_le_lem_820 matrix_linear_eq_lem_6488
    (fin_place_eq_lem_42 WittSubspaceNs430.WittSubspaceNs58.prime_spectrum_fin_place_ideal_eq_lem_6) matrix_linear_prop_of_matrix_lem_232 IsCoeffNatDegLePred16 convexMeasureDef_208)

theorem core_arithmetic_prop_lem_512 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs518) (convexMeasureDef_208 : PolynomialRingsNs1930.AbelianHeightsNs338.SumStruct158) :
    CountingFieldsBounds.AllCountsWith towerConst :=
  polynomial_rings_prop_lem_74 (core_arithmetic_eq_lem_13762 witt_subspace_eq_of_mvpoly_poly_lem_350) core_arithmetic_prop_lem_2590 convexMeasureDef_208

end ExplicitBounds.CountingFieldsBounds.TowerConstants
