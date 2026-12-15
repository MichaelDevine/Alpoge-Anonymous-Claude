import Proofs.LinearRecurrence.CoreArithmeticNs2980LinearRecurrenceEqPart2
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.LinearRecurrence.LinearRecurrenceNs168ComplexAnalytic6
import Proofs.CoreArithmetic.CoreArithmeticNs2980CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
open Matrix Polynomial
open L (MatrixLinearNs2814)
open PolynomialRingsNs1684 (ConvexMeasureSitesNs matrixMatrixDef_106 CoreArithmeticNs3878)
open TensorLiouvilleNs180 (IsMvpolyPolyCoeffNeZeroPred artin_galois_ne_zero_lem_834)
variable {p n : ℕ} {δ : CoreArithmeticNs1920 n ℚ}
variable (s : (minpoly ℚ δ).Separable)
include s
omit s
variable (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) (grp : IsPrimeCoprimeAbsExistsPred2) (red : IsCoreArithmeticExistsPred260) (rat : IsArtinGaloisIffPred130) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (sum_le_of_card_lem_18 : IsCardExistsPred70) (sum_eq_lem_2258 : IsArtinGaloisMemPred10)
include matrix_linear_exists_lem_470 sqrtNormIntegralDef witt_subspace_eq_lem_2272 witt_subspace_le_lem_560 grp red rat coeff_nat_deg_sum_iff_lem sum_le_of_card_lem_18 sum_eq_lem_2258
theorem linear_recurrence_eq_lem_1012 (cn : PureShimuraBounds.LinearRecurrenceNs168.TensorLiouvilleNs22) (IsNormAbsLtPred : PureShimuraBounds.LinearRecurrenceNs168.IsCoprimeEqZeroPred2) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) : IsCoprimeEqZeroPred4 :=
  fun D C g s => by
  obtain ⟨c1, -, grp'⟩ := grp D C g s
  obtain ⟨c2, -, tensor_liouville_exists_lem_58⟩ := red D C g s
  obtain ⟨matrix_linear_eq_lem_12938, -, linear_recurrence_eq_lem_644⟩ := rat D C g s
  obtain ⟨combinatoricsGraphDef_634, -, sum_le_of_card_lem_18⟩ := sum_le_of_card_lem_18 D C g s
  obtain ⟨combinatoricsGraphDef_290, -, fin⟩ := core_arithmetic_eq_lem_3286 grp red rat coeff_nat_deg_sum_iff_lem D C g s
  obtain ⟨polynomial_rings_prop_lem_1164, core_arithmetic_le_lem_6436, sum_eq_lem_2258⟩ := sum_eq_lem_2258 D C g s
  have k := fun p [Fact p.Prime] e eg (l : c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + 3 < p) => cn D C p e (by omega) c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 (grp' p e eg (by omega))
    (tensor_liouville_exists_lem_58 p e eg (by omega)) (linear_recurrence_eq_lem_644 p e eg (by omega)) (sum_le_of_card_lem_18 p e eg (by omega)) (fin p e eg (by omega))
  exact ⟨c1 + c2 + matrix_linear_eq_lem_12938 + 2 * combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 + 3, by omega, fun p _ e eg l P b γ u t θ N w w' 𝔱 U x a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 artin_galois_le_lem_2288 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 =>
    IsNormAbsLtPred D C p e (by omega) _ c1 c2 polynomial_rings_prop_lem_1164 (artin_galois_exists_lem_806 D _ s g.matrix_linear_mem_of_mvpoly_poly_lem_134).1 (k p e eg (by omega)) (grp' p e eg (by omega)) (tensor_liouville_exists_lem_58 p e eg (by omega)) core_arithmetic_le_lem_6436
      (sum_eq_lem_2258 p e eg (by omega)) P b γ u t θ N w w' 𝔱 U x a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 artin_galois_le_lem_2288 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 _ (by omega)⟩
theorem linear_recurrence_eq_lem_642 (cn : PureShimuraBounds.LinearRecurrenceNs168.TensorLiouvilleNs22) (IsNormAbsLtPred : PureShimuraBounds.LinearRecurrenceNs168.IsLinearRecurrenceLePred8) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) : IsArtinGaloisLtPred20 :=
  fun r₀ c₁ abelianHeightsDef_526 _ D C g s => by
  obtain ⟨c1, -, grp'⟩ := grp D C g s
  obtain ⟨c2, -, tensor_liouville_exists_lem_58⟩ := red D C g s
  obtain ⟨matrix_linear_eq_lem_12938, -, linear_recurrence_eq_lem_644⟩ := rat D C g s
  obtain ⟨combinatoricsGraphDef_634, -, sum_le_of_card_lem_18⟩ := sum_le_of_card_lem_18 D C g s
  obtain ⟨combinatoricsGraphDef_290, -, fin⟩ := core_arithmetic_eq_lem_3286 grp red rat coeff_nat_deg_sum_iff_lem D C g s
  obtain ⟨polynomial_rings_prop_lem_1164, core_arithmetic_le_lem_6436, sum_eq_lem_2258⟩ := sum_eq_lem_2258 D C g s
  have k := fun p [Fact p.Prime] e eg (l : c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + 3 < p) => cn D C p e (by omega) c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 (grp' p e eg (by omega))
    (tensor_liouville_exists_lem_58 p e eg (by omega)) (linear_recurrence_eq_lem_644 p e eg (by omega)) (sum_le_of_card_lem_18 p e eg (by omega)) (fin p e eg (by omega))
  obtain ⟨z, hz⟩ : PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 D.n) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun z : ℕ => PureShimuraBounds.LinearRecurrenceNs168.absDef_26 D.n (PureShimuraBounds.LinearRecurrenceNs168.complexAnalyticDef_6 D.n) = z :=
    .intro _ (b := by unfold PureShimuraBounds.LinearRecurrenceNs168.absDef_26 PureShimuraBounds.LinearRecurrenceNs168.artinGaloisDef_34 PureShimuraBounds.LinearRecurrenceNs168.linearRecurrenceDef_38 PureShimuraBounds.LinearRecurrenceNs168.complexAnalyticDef_6 PureShimuraBounds.CoreArithmeticNs2564.K; infer_instance) rfl
  exact ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 + 3 + (c₁ + (1 + (2 * combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + 1) + c₁) * (z + (z + 1) * z)), by omega, fun p _ e eg l =>
    IsNormAbsLtPred D C p e (by omega) _ c2 polynomial_rings_prop_lem_1164 r₀ c₁ _ (artin_galois_exists_lem_806 D _ s g.matrix_linear_mem_of_mvpoly_poly_lem_134).1 (k p e eg (by omega)) (tensor_liouville_exists_lem_58 p e eg (by omega)) (sum_eq_lem_2258 p e eg (by omega)) abelianHeightsDef_526
      (hz ▸ Nat.le_add_left _ _)⟩
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
