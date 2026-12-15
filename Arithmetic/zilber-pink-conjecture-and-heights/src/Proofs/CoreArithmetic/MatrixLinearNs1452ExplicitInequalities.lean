import Proofs.CombinatoricsGraph.MatrixLinearNs1452ThreeSiteGhz
import Proofs.MatrixLinear.MatrixLinearNs1452Matrix8

set_option autoImplicit false
namespace PureShimuraBounds.MatrixLinearNs1452
open PureShimura PureShimura.MatrixLinearNs1452
structure ExplicitInequalities (F : ℕ → ℕ) : Prop where
  threeSiteGhzOrWittVar : CombinatoricsGraphNs1088 F MatrixStruct62 rfl
  rel : CombinatoricsGraphNs1088 F MvpolyPolyStruct108 rfl
  sc : CombinatoricsGraphNs1088 F CurveReduction rfl
  matrix_linear_mem_of_mvpoly_poly_lem_134 : CombinatoricsGraphNs1088 F IsFinrankExistsPred134 rfl
  aut : CombinatoricsGraphNs1088 F IsArtinGaloisExistsPred448 rfl
  combinatorics_graph_exists_lem_480 : CombinatoricsGraphNs1088 F IsCardExistsPred128 rfl
  matrix_exists_lem_156 : CombinatoricsGraphNs1088 F IsMatrixLinearExistsPred484 rfl
  lb : CombinatoricsGraphNs1088 F IdealPrimeStruct52 rfl
  matrix_linear_le_lem_378 : CombinatoricsGraphNs1088 F IsArtinGaloisLtPred84 rfl
  matrix_linear_eq_lem_3298 : CombinatoricsGraphNs1088 F MatrixLinearNs2.IsCardNcardAbsIffPred rfl
  card_le_of_mvpoly_poly_lem_20 : CombinatoricsGraphNs1088 F TensorLiouvilleNs22 rfl
  combinatorics_graph_eq_lem_3268 : CombinatoricsGraphNs1088 F IsMatrixLinearExistsPred376 rfl
  matrix_linear_prop_lem_1014 : CombinatoricsGraphNs1088 F IsMatrixLinearExistsPred404 rfl
  fact : CombinatoricsGraphNs1088 F ArtinGaloisNs1064.IsDiffDerivInjEventuallyPred rfl
  norm_le_lem_46 : CombinatoricsGraphNs1088 F ArtinGaloisNs1064.IsPolyNatDegExistsPred rfl
  reg : CombinatoricsGraphNs1088 F LinIndepAbsStruct rfl
  matrixLinearDef_1370 : CombinatoricsGraphNs1088 F CoreArithmeticNs3092 rfl
  inv : CombinatoricsGraphNs1088 F IsMatrixLinearExistsPred482 rfl
  core_arithmetic_prop_of_prime_lem_8 : CombinatoricsGraphNs1088 F IsIdealExistsPred12 rfl
  lang : CombinatoricsGraphNs1088 F IsIdealIffPred6 rfl
  nil : CombinatoricsGraphNs1088 F IsMatrixLinearExistsPred628 rfl
theorem schemes_curves_prop_lem_20 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : ExplicitInequalities F :=
  ⟨threeSiteGhzOrWittVar.to g, rel.to g, matrix_linear_eq_of_mvpoly_poly_lem_4.to g, matrix_linear_mem_of_mvpoly_poly_lem_134.to g, polynomial_rings_eq_lem_90.to g, combinatorics_graph_exists_lem_480.to g, matrix_exists_lem_156.to g, coreArithmeticDef_106.to g, matrix_linear_le_lem_378.to g, matrix_linear_eq_lem_3298.to g, card_le_of_mvpoly_poly_lem_20.to g, combinatorics_graph_eq_lem_3268.to g, matrix_linear_prop_lem_1014.to g, core_arithmetic_eq_lem_178.to g,
    norm_le_lem_46.to g, matrixDef_8.to g, matrixLinearDef_1370.to g, core_arithmetic_eq_lem_90.to g, core_arithmetic_prop_of_prime_lem_8.to g, abelian_heights_eq_lem_20.to g, witt_subspace_exists_lem_2.to g⟩

end PureShimuraBounds.MatrixLinearNs1452
