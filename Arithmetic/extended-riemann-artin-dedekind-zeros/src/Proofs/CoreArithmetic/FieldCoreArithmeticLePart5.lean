module
public import Proofs.CoreArithmetic.FieldCoreArithmetic2066
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.WittSubspace.WittSubspaceNs806MatrixSumLePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem core_arithmetic_le_lem_3256 (𝔟 : MatrixLinearNs1896 M) : (Z.coreArithmeticDef_2066 𝔟).ConvexMeasureNs82 := by
  intro α β e
  have key : ∀ a b : O,
      (Z.red (𝔟.b e)).map (matrixDef_328 (ι a) (ι b) e) ≤ Z.red (𝔟.b (e + 1)) := by
    intro a b
    have h1 := Z.convex_measure_le_of_matrix_lem_34 (matrixDef_328 a b e) (𝔟.b e)
    rw [matrix_linear_eq_lem_4606] at h1
    refine h1.trans (Z.red.monotone ?_)
    simp only [toF]
    rw [matrix_linear_eq_lem_4606]
    exact 𝔟.sat.mul _ _ e
  have hsplit : matrixDef_328 α β e = α • matrixDef_328 (1 : PrimeZmodPrimeStruct P) 0 e + β • matrixDef_328 (0 : PrimeZmodPrimeStruct P) 1 e := by
    ext i j
    simp only [matrixDef_328, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  show (Z.red (𝔟.b e)).map (matrixDef_328 α β e) ≤ Z.red (𝔟.b (e + 1))
  rw [hsplit]
  refine (WittSubspaceNs806.matrix_sum_le_lem _ _ _).trans (sup_le ?_ ?_)
  · refine (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 _ _ _).trans ?_
    simpa using key 1 0
  · refine (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 _ _ _).trans ?_
    simpa using key 0 1

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
