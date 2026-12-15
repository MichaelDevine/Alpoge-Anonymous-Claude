import Proofs.CoreArithmetic.MatrixLinearNs812SumExistsInj
import Proofs.CoreArithmetic.CoreArithmeticNs2006CoreArithmeticExists

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.CoreArithmeticNs2006
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs806 PureShimuraBounds PureShimuraBounds.K
open PureShimuraBounds.PolynomialRingsNs736 (matrix_linear_le_lem_2262 matrix_le_lem_198)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : PolynomialRingsNs280}
theorem combinatoricsGraphDef_124 (l1 : MatrixLinearNs2372.coefficientNorm) (core_arithmetic_le_lem_2090 : MatrixLinearNs2372.ConvexMeasureNs386) (pt : MatrixLinearNs642.IsPolynomialRingsExistsPred100) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) {k : ℕ} (l : k ≤ R) (s : ContainsSpecialLinear R) :
    ∃ (G : PolynomialRingsNs280) (ρ : IsPolynomialRingsEqPred490 G.n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 k ℚ) (π : _), IsInjSumIffPred G ρ π ∧ ArtinGaloisNs818 G (A 74 R) ∧ ∀ i, MatrixLinearNs1734 (A 74 R) (ρ (Pi.single i 1)) := by
  obtain ⟨n, n1, L, b, h, mvpoly_poly_eq_lem_1986, c1⟩ := MatrixLinearNs812.core_arithmetic_exists_lem_686 k
  obtain ⟨y, m, π, t⟩ := MatrixLinearNs812.core_arithmetic_exists_lem_530 l1 core_arithmetic_le_lem_2090 pt on h
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 s) k 0 := ⟨l⟩
  obtain ⟨T, t0, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ : ∃ T, ContainsSpecialLinear T ∧ (k + k) * (k + k) ≤ T ∧ 2 * (k + k) ^ 4 ≤ T ∧ k + k ≤ T ∧ A 65 T ≤ A 74 R :=
    ⟨(coreArithmeticDef_2880 s).convex_measure_le_lem_54 9, (coreArithmeticDef_2880 s).abs_lt_lem_418 9, absDef (coreArithmeticDef_2880 s) _ 9, absDef (coreArithmeticDef_2880 s) _ 9, absDef (coreArithmeticDef_2880 s) _ 9, (Function.iterate_add_apply (ack 6) 65 9 R).ge⟩
  have c : ∀ {x : ℤ} {Z : ℕ}, x.natAbs ≤ Z → |x| ≤ Z := fun h => (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 h)
  obtain ⟨z, o, a⟩ := PolynomialRingsNs736.CoreArithmeticNs2006.core_arithmetic_exists_lem_504 ⟨n, L, y, m⟩ t0 ⟨n1.trans t1, fun i j l => c ((c1 i j l).trans t2)⟩
  replace a := matrix_le_lem_198 a matrix_linear_lt_lem_352
  replace matrix_linear_lt_lem_352 := (P.matrix_linear_le_lem_576 65 T).trans matrix_linear_lt_lem_352
  generalize A 74 R = Z at *
  exact ⟨⟨n, L, z, matrix_linear_mem_lem_2604 o⟩, MatrixLinearNs812.core_arithmetic_le_lem_14 ℚ b, π, ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, (congrArg (Set.BijOn π _) (matrix_linear_iff_lem_1008 o)).mpr t.2.2.2.2.1, t.2.2.2.2.2⟩,
    ⟨t0.trans matrix_linear_lt_lem_352, ⟨n1.trans (t1.trans matrix_linear_lt_lem_352), fun i j l => c ((c1 i j l).trans (t2.trans matrix_linear_lt_lem_352))⟩, a⟩, fun i p q =>
      (congrArg (PolynomialRingsNs410 Z) (congrFun₂ (MatrixLinearNs812.matrix_linear_eq_lem_12418 i) p q)).mpr (PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (c ((mvpoly_poly_eq_lem_1986 i p q).trans (matrix_linear_le_lem_2088.trans matrix_linear_lt_lem_352))) (P.IsCoreArithmeticEqPred2 (t0.trans matrix_linear_lt_lem_352)))⟩
end MixedShimuraBounds.CoreArithmeticNs2006
