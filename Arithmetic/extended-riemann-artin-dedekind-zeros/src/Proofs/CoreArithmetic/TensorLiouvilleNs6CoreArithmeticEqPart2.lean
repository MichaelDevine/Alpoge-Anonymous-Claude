module
public import Proofs.CoreArithmetic.FieldToF

@[expose] public section

noncomputable section
open scoped ENNReal
namespace AnalyticZeroFree.Field.TensorLiouvilleNs6
open PlacedTensorLiouville
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem core_arithmetic_eq_lem_14748 : B.IsPolynomialRingsExistsPred102 (⊤ : M.Sub κ) = B.T.o.pow κ := by
  have h := B.prop_fld_224 (⊤ : M.Sub κ)
  exact Closed2.ConvexMeasureNs26.abs_le_lem_12 h.1 Closed2.card_eq_zero_lem_52.1 h.1.2.1
    (le_of_eq (by rw [Closed2.card_eq_zero_lem_52.2, h.2, ConvexMeasureNs826.card_eq_lem_38, B.convex_measure_eq_lem_1214, mul_one]))

theorem matrix_eq_lem_1346 : B.IsPolynomialRingsExistsPred102 (⊥ : M.Sub κ) = ⊥ := by
  have h := B.prop_fld_224 (⊥ : M.Sub κ)
  exact (Closed2.ConvexMeasureNs26.abs_le_lem_12 Closed2.convex_measure_eq_zero_lem_876.1 h.1 bot_le
    (le_of_eq (by rw [h.2, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, Closed2.convex_measure_eq_zero_lem_876.2]))).symm

theorem matrix_eq_lem_1782 (S S' : M.Sub κ) : B.IsPolynomialRingsExistsPred102 (S ⊓ S') = B.IsPolynomialRingsExistsPred102 S ⊓ B.IsPolynomialRingsExistsPred102 S' := by
  classical
  have h := B.core_arithmetic_eq_of_matrix_prime_lem_12 (1 : Matrix κ κ O) S S'
  simpa [toF, Matrix.map_one, CoreArithmeticNs170.Sub.matrix_eq_lem_2506] using h

end AnalyticZeroFree.Field.TensorLiouvilleNs6
