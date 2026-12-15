import Proofs.CoreArithmetic.MixedShimuraBoundsCoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs2006CombinatoricsGraph124
import Proofs.CoreArithmetic.CoreArithmeticNs2006ContEq14
import Proofs.MatrixLinear.CoreArithmeticNs2006MatrixLinearExists
import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists

set_option autoImplicit false
namespace MixedShimuraBounds.CoreArithmeticNs2006
open PureShimura PureShimuraBounds PureShimuraBounds.K
variable {F : ℕ → ℕ} (g : PolynomialRingsNs712 F)
include g
theorem core_arithmetic_eq_lem_25282 (pd : MatrixLinearNs806.ArtinGaloisNs40) : IsCoreArithmeticExistsPred32 (IsCombinatoricsGraphLePred60 F) := fun D D' R a b =>
  let ⟨E, e, h⟩ := pd D D'; ⟨E, e, h, PolynomialRingsNs736.matrix_linear_le_lem_2262 (core_arithmetic_eq_lem_7150 h a b) (absDef (coreArithmeticDef_1832 g a.1) (R + R) 99)⟩
theorem matrix_linear_exists_of_lin_indep_matrix_lem (pd : MatrixLinearNs806.ArtinGaloisNs40) (l1 : MatrixLinearNs2372.coefficientNorm) (core_arithmetic_le_lem_2090 : MatrixLinearNs2372.ConvexMeasureNs386) (pt : MatrixLinearNs642.IsPolynomialRingsExistsPred100) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) : IsPolynomialRingsExistsPred346 (IsCombinatoricsGraphLePred60 F) := fun _ D R l s => by
  obtain ⟨G, ρ, π, t, v, h⟩ := combinatoricsGraphDef_124 l1 core_arithmetic_le_lem_2090 pt on l s.1
  obtain ⟨E, e, p⟩ := pd G D
  have w : A 74 R + A 74 R ≤ IsCombinatoricsGraphLePred60 F R := (absDef (coreArithmeticDef_2880 s.1) ((coreArithmeticDef_2880 s.1).convex_measure_le_lem_54 74 + (coreArithmeticDef_2880 s.1).convex_measure_le_lem_54 74) 75).trans (core_arithmetic_le_lem_2526 g (n := 99) (by omega) R)
  have u := PolynomialRingsNs736.matrix_linear_le_lem_2262 s (P.matrix_linear_le_lem_576 74 R)
  have o := le_of_add_le_left w
  exact ⟨⟨D, G, E, ρ, π, e, t, p⟩, rfl, PolynomialRingsNs736.matrix_linear_le_lem_2262 u o, PolynomialRingsNs736.matrix_linear_le_lem_2262 v o, PolynomialRingsNs736.matrix_linear_le_lem_2262 (core_arithmetic_eq_lem_7150 p v u) w, fun i => PolynomialRingsNs736.combinatorics_graph_le_lem_3198 (h i) o⟩
theorem core_arithmetic_eq_lem_22920 (matrix_linear_le_lem_2338 : MatrixLinearNs1876.IsCoreArithmeticExistsPred210) (red : PureShimuraBounds.IsArtinGaloisExistsPred504 F) : IsCoreArithmeticExistsPred354 (IsCombinatoricsGraphLePred60 F) := fun D R s _ _ _ u v w ⟨_, a, d⟩ ⟨_, b, e⟩ =>
  let ⟨_, c, h⟩ := matrix_linear_le_lem_2338 D R s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  matrix_linear_exists_lem_1496 g c (fun U X k => (h U X k).1) red s u v w a d b e
end MixedShimuraBounds.CoreArithmeticNs2006
