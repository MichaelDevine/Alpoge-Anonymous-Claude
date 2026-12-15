module
public import Proofs.ConvexMeasure.FieldConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216CoreArithmeticEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasureEq

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem core_arithmetic_le_of_matrix_det_lem_10 (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (PrimeZmodPrimeStruct P)} (hgx : g.map ι = matrixDef_26 x) {y : M.F} {n : ℕ} (hy : ConvexMeasureNs836 y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.matrixDef_630 (toF g) y n ≤ tensorLiouvilleDef_126 (Z.primeDef_126 y) (Z.coreArithmeticDef_1612 c (matrixMatrixDef_62 (matrixDef_26 x))) + Z.CoreArithmeticNs28 c x q := by
  have hG := Z.convex_measure_le_of_matrix_det_lem_12 c hg hgx hy hq
  have hd : (matrixDef_26 x).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  have hyR := Z.core_arithmetic_eq_lem_15428 hy
  rw [← CoreArithmeticNs2430.matrix_linear_eq_lem_8522 hd (Z.coreArithmeticDef_1148 c) hyR] at hG
  have hf := CoreArithmeticNs2430.convex_measure_le_lem_3826 hd (Z.coreArithmeticDef_1148 c) (Z.primeDef_126 y)
  have he : Z.coreArithmeticDef_1612 c (matrixMatrixDef_62 (matrixDef_26 x)) = (Z.coreArithmeticDef_1148 c).convex_measure_eq_lem_120 (matrixMatrixDef_62 (matrixDef_26 x)) := rfl
  rw [he]
  linarith

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
