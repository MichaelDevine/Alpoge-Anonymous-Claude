module
public import Proofs.CoreArithmetic.FieldPrimePrime4
public import Proofs.ConvexMeasure.FieldConvexMeasure480
public import Proofs.CoreArithmetic.CoreArithmeticNs2216CoreArithmeticEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart12

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem matrix_linear_le_of_matrix_det_lem_52 (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (PrimeZmodPrimeStruct P)} (hgx : g.map ι = matrixDef_26 x) {y : M.F} {n : ℕ} (hy : ConvexMeasureNs836 y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.matrixDef_630 (toF g) y n ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 x (Z.primeDef_126 y) (Z.coreArithmeticDef_1930 c) + Z.CoreArithmeticNs28 c x q := by
  have hd : (matrixDef_26 x).det ≠ 0 := by cases x <;> simp [matrixDef_26, Matrix.det_fin_two]
  rw [Z.core_arithmetic_eq_lem_5982, CoreArithmeticNs2430.matrix_linear_eq_lem_8522 hd (Z.coreArithmeticDef_1148 c) (Z.core_arithmetic_eq_lem_15428 hy)]
  exact Z.convex_measure_le_of_matrix_det_lem_12 c hg hgx hy hq

theorem matrix_linear_le_of_matrix_det_lem_2 (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (PrimeZmodPrimeStruct P)} (hgx : g.map ι = matrixDef_26 x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.convex_measure_le_lem_46 (toF g) z ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 x (Z.primeDef_126 z) (Z.coreArithmeticDef_1930 c) + Z.CoreArithmeticNs28 c x q := by
  rw [Z.core_arithmetic_eq_lem_5982]
  exact Z.convex_measure_le_of_matrix_det_lem_2 c hg hgx hlo hhi hq

end CoreArithmeticNs2216
end AnalyticZeroFree.Field
