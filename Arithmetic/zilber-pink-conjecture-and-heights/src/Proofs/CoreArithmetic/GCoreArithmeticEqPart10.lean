import Proofs.AbelianHeights.GWittSubspaceLe
import Proofs.PolynomialRings.ArtinGaloisNs298PolynomialRingsNs256
import Proofs.AbelianHeights.AbelianHeightsNs132Tendsto

set_option autoImplicit false

namespace ArtinGaloisNs298.G
open MatrixLinearNs2372 CoreArithmeticNs1418 CoreArithmeticNs1418.G

theorem core_arithmetic_eq_lem_10798 (p1 : CurveReduction.PolynomialRingsNs244) : H.MvpolyPolyInfPlaceStruct4 (absDef_436 20) :=
  abelian_heights_prop_lem_124 p1 (Arithmetic2.PointBounds.abelian_heights_eq_lem_3092 Arithmetic2.AllDegreesForm.WittSubspaceNs612.core_arithmetic_eq_lem_16780 _ Arithmetic2.PointBounds.core_arithmetic_eq_lem_7970) fun Z IsConvexMeasureExistsPred82 => by
    have e : ∀ x, AbcStatement.tower 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
    have hn := le_refl Z
    refine (?_ : Le 20 Z _) IsConvexMeasureExistsPred82
    beta_reduce
    rw [e]
    repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14

theorem core_arithmetic_le_lem_6558 (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) : H.IsFinrankLePred28 := fun g M l R f =>
  have hM : M ≤ R := (core_arithmetic_le_lem_4468 95 M).trans f.1
  (AbelianHeightsNs132.abelian_heights_prop_lem_188 h0 (l.absProdDef_2.mono hM) f.2 l.1 hM (l.core_arithmetic_le_lem_20 (N.abelian_heights_ne_zero_lem_330 _ g)
    (up (combinatorics_graph_le_lem_2740 combinatorics_graph_eq_lem_3160 (ConvexMeasureSitesNs.matrix_linear_mem_of_mvpoly_poly_lem_134 g) (Nat.le_add_right _ _) (combinatorics_graph_le_lem_30 (ConvexMeasureSitesNs.matrix_linear_mem_of_mvpoly_poly_lem_134 g)))))).mono (up le_rfl)

theorem complex_analytic_prop_lem_94 (h : OptimalSubvarieties.MatrixLinearNs1842.IsSumProdExistsPred4 7) : H.IsMatrixLinearExistsPred482 := fun g M l r 𝔲 D _ _ T hT k e => (h g M l r 𝔲 D).1 T hT k e

end ArtinGaloisNs298.G
