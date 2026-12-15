module
public import Proofs.CoreArithmetic.FieldToF
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216CoreArithmeticEqPart2

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.CoreArithmeticNs2216
open PlacedTensorLiouville CoreArithmeticNs3666
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem core_arithmetic_eq_lem_15428 {z : M.F} {R' : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 z R') : ConvexMeasureNs2026.ConvexMeasureNs836 (Z.primeDef_126 z) R' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [convex_measure_eq_lem_2754, convex_measure_eq_lem_2754, h1 a]
  · rw [convex_measure_eq_lem_2754, h2]
    exact core_arithmetic_eq_lem_9696 Z
  · rw [convex_measure_eq_lem_2754, h3]
    exact matrix_le_lem_114 Z

theorem core_arithmetic_eq_lem_10366 (z : M.F) (R' : ℕ) : ConvexMeasureNs2026.matrixDef_52 (Z.primeDef_126 z) R' = Z.red (ConvexMeasureNs2026.matrixDef_52 z R') := by
  unfold ConvexMeasureNs2026.matrixDef_52
  rw [witt_subspace_eq_lem_1636]
  simp only [convex_measure_eq_lem_2754]

end AnalyticZeroFree.Field.CoreArithmeticNs2216
