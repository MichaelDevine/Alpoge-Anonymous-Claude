import Proofs.CoreArithmetic.BoxCoreArithmeticNs2362Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs2362

theorem matrix_eq_lem_1126 (K : Type) [CommRing K] :
    matrixMatrixDef_262 K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
  ext i (j | j) <;> simp

theorem log_ne_zero_of_matrix_lem (A : ConvexMeasureReductionNs) (P : Nat.Primes) {U U' : A.M.Sub Unit} (h : A.ConvexMeasureNs104 U) (h' : A.ConvexMeasureNs104 U') :
    A.B.matrixMatrixPrimeDef P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.convex_measure_eq_lem_4092 U') ≠ ∞ := by
  have sum := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.convex_measure_eq_lem_4092 U') (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 h h')
  have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])

theorem matrix_eq_of_prime_lem_28 (A : ConvexMeasureReductionNs) (P : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.matrixMatrixPrimeDef P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.convex_measure_eq_lem_4092 U') =
      (A.B.pl P).T.rel (A.B.IsPolynomialRingsExistsPred102 P (U ⊔ U')) (A.B.IsPolynomialRingsExistsPred102 P U ⊔ A.B.IsPolynomialRingsExistsPred102 P U') := by
  rw [CoreArithmeticNs2482.matrixMatrixPrimeDef, matrix_eq_lem_1126, CoreArithmeticNs170.Sub.matrix_eq_lem_624, A.B.prop_fld_1888, CoreArithmeticNs170.Sub.matrix_eq_lem_624]
  simp only [CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem core_arithmetic_eq_lem_18436 (A : ConvexMeasureReductionNs) (P : A.CoreArithmeticInjNs2) (U U' : A.M.Sub Unit) :
    ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P (U ⊔ U')) (A.zmodZmodDef P U ⊔ A.zmodZmodDef P U') =
      ((A.tensor_liouville_le_lem_2 P).M.rel (A.zmodZmodDef P (U ⊔ U')) (A.zmodZmodDef P U ⊔ A.zmodZmodDef P U')).toReal := by
  have le : A.zmodZmodDef P U ⊔ A.zmodZmodDef P U' ≤ A.zmodZmodDef P (U ⊔ U') := (A.zmodZmodDef P).mono.le_map_sup U U'
  rw [ConvexMeasureNs826.convex_measure_eq_lem_1834 le, ConvexMeasureNs826.core_arithmetic_le_lem_3296 le]

theorem core_arithmetic_eq_lem_11762 (A : ConvexMeasureReductionNs) (P : A.CoreArithmeticInjNs2) (U U' : A.M.Sub Unit) :
    ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P (U ⊓ U')) (A.zmodZmodDef P U ⊓ A.zmodZmodDef P U') =
      ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P (U ⊔ U')) (A.zmodZmodDef P U ⊔ A.zmodZmodDef P U') := by
  have le₁ : A.zmodZmodDef P U ⊔ A.zmodZmodDef P U' ≤ A.zmodZmodDef P (U ⊔ U') := (A.zmodZmodDef P).mono.le_map_sup U U'
  have le₂ : A.zmodZmodDef P (U ⊓ U') ≤ A.zmodZmodDef P U ⊓ A.zmodZmodDef P U' := (A.zmodZmodDef P).mono.map_inf_le U U'
  rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs826.convex_measure_eq_lem_1834 le₁, ConvexMeasureNs826.convex_measure_eq_lem_1834 le₂]
  have above := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 U U'
  have below := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (A.zmodZmodDef P U) (A.zmodZmodDef P U')
  simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920, A.convex_measure_eq_lem_6836] at above below ⊢
  linarith

theorem log_card_sum_le_lem_2 (A : ConvexMeasureReductionNs) {U U' : A.M.Sub Unit} (h : A.ConvexMeasureNs104 U) (h' : A.ConvexMeasureNs104 U') (P : Nat.Primes)
    (s : Finset (A.CoreArithmeticNs16 →+* WittSubspaceNs46 P)) :
    ∑ τ ∈ s, ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef ⟨P, τ⟩ (U ⊔ U')) (A.zmodZmodDef ⟨P, τ⟩ U ⊔ A.zmodZmodDef ⟨P, τ⟩ U') ≤ A.dim * A.B.matrixPrimeDef_8 P U U' := by
  have bound := A.B.convex_measure_le_of_matrix_lem_34 P s (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.convex_measure_eq_lem_4092 U')
  have fin := log_ne_zero_of_matrix_lem A P h h'
  rw [← CoreArithmeticNs2482.matrixMatrixPrimeDef] at bound
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    matrix_eq_of_prime_lem_28] at real
  simp only [matrix_eq_lem_1126, CoreArithmeticNs170.Sub.matrix_eq_lem_624, A.B.matrix_linear_eq_of_finrank_lem_2, CoreArithmeticNs170.Sub.matrix_eq_lem] at real
  rw [Finset.sum_congr rfl fun τ _ => core_arithmetic_eq_lem_18436 A ⟨P, τ⟩ U U']
  exact real

end CoreArithmeticNs2362

open CoreArithmeticNs2362 in
theorem core_arithmetic_eq_lem_22344 : CoreArithmeticNs2362 := by
  intro A U U' h h'
  have sup : A.Below (fun P => ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P (U ⊔ U')) (A.zmodZmodDef P U ⊔ A.zmodZmodDef P U')) (fun ℓ => A.B.matrixPrimeDef_8 ℓ U U') :=
    ⟨fun P => by simp only [core_arithmetic_eq_lem_18436]; exact ENNReal.toReal_nonneg, log_card_sum_le_lem_2 A h h'⟩
  refine ⟨sup, ?_⟩
  simpa only [core_arithmetic_eq_lem_11762] using sup

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
