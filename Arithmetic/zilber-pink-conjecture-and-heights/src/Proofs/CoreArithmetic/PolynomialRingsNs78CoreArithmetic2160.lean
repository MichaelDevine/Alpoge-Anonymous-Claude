import Proofs.MatrixLinear.PolynomialRingsNs78TotDegExists
import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticEq
import Proofs.CoreArithmetic.JArtinGaloisNs934

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs78
open PureShimura J
theorem core_arithmetic_prop_lem_2160 {F : ℕ → ℕ} {S : WittSubspaceNs1120} (ty : PolynomialRingsNs606.IsLinearRecurrenceLePred2) (el : PolynomialRingsNs606.artinGaloisDef_426) (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (val_fld_3346 : PureShimura.F.PolynomialRingsNs1912) (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (ul : PolynomialRingsNs606.IsCardExistsPred118)
    (polynomial_rings_iff_lem_218 : PolynomialRingsNs606.IsPolynomialRingsExistsPred204) (fr : ConvexMeasureStruct12) (g : PolynomialRingsNs712 F) (core_arithmetic_eq_lem_17608 : J.MonoAbsStruct F) (mvpoly_poly_tot_deg_le_lem_236 : IsMvpolyPolyDerivEventuallyPred2 F) (ws : X.CoreArithmeticNs3754 F S) : IsTotDegExistsPred14 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)) := fun D D' R c c' => by
  obtain ⟨n, l, h⟩ := matrix_linear_prop_of_matrix_lem ty el matrix_linear_eq_lem_1756 val_fld_3346 artinGaloisDef_260 cn ul polynomial_rings_iff_lem_218 fr g core_arithmetic_eq_lem_17608 c.core_arithmetic_eq_lem_15082 (mvpoly_poly_tot_deg_le_lem_236 D R _ (artinGaloisDef_132 c) le_rfl).1 (mvpoly_poly_tot_deg_le_lem_236 D' R _ (artinGaloisDef_132 c') le_rfl).1
    fun n R' a b d => (ws D n R' (c.mono ((core_arithmetic_le_lem_8 g R).trans a)) b d).mvpolyPolyDef_720
  exact ⟨n, l.trans ((absSumDef_8 g R 2 99).trans (combinatorics_graph_le_lem_2134 (core_arithmetic_eq_lem_8354 g) R)), fun j R' a b => (h j _ (g.mono a) (b.trans (core_arithmetic_le_lem_8 g R'))).up
    (((core_arithmetic_eq_lem_8354 g).mono (combinatorics_graph_le_lem_2134 g R')).trans (absSumDef_8 (core_arithmetic_eq_lem_8354 g) R' 2 99))⟩
end PureShimuraBounds.PolynomialRingsNs78
