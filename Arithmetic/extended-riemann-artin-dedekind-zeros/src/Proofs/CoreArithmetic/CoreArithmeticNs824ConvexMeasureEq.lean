module
public import Proofs.CoreArithmetic.PolynomialRingsNs2332MatrixLinearLt
public import Proofs.CoreArithmetic.FieldPrimePrime4

@[expose] public section

noncomputable section

open scoped NNReal

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.PolynomialRingsNs2332

variable {P : Nat.Primes} {M : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)} (j : ℕ)

theorem convex_measure_eq_lem_2858 {ξ : ConvexMeasureNs1422 (primePrimeDef_4 P) M} (hξ : ξ.ConvexMeasureNs310) :
    ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := primePrimeDef_4 P) (M := M))^[j] ξ).ConvexMeasureNs310 := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact core_arithmetic_eq_lem_5444 (K := PrimeZmodPrimeStruct P) (p := (P : ℕ)) j hξ

theorem convex_measure_eq_lem_120 (ξ : ConvexMeasureNs1422 (primePrimeDef_4 P) M) (s : OnePoint (PrimeZmodPrimeStruct P)) :
    ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := primePrimeDef_4 P) (M := M))^[j] ξ).convex_measure_eq_lem_120 s = ξ.convex_measure_eq_lem_120 ((primePrimeDef_4 P).up j s) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact matrix_eq_lem_2380 (K := PrimeZmodPrimeStruct P) (p := (P : ℕ)) j ξ s

theorem witt_subspace_eq_of_matrix_zmod_lem (ξ : ConvexMeasureNs1422 (primePrimeDef_4 P) M) : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := primePrimeDef_4 P) (M := M))^[j] ξ) = norm_integral_eq_of_measurable_lem ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact core_arithmetic_eq_lem_25134 (K := PrimeZmodPrimeStruct P) (p := (P : ℕ)) j ξ

theorem matrix_linear_eq_lem_6834 (ξ : ConvexMeasureNs1422 (primePrimeDef_4 P) M) (y : M.F) :
    tensorLiouvilleDef_126 ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := primePrimeDef_4 P) (M := M))^[j] ξ) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 P) y) = tensorLiouvilleDef_126 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 P) y) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact abs_eq_lem_1484 (K := PrimeZmodPrimeStruct P) (p := (P : ℕ)) j ξ y

theorem convex_measure_eq_lem_6368 (ξ : ConvexMeasureNs1422 (primePrimeDef_4 P) M) (s : OnePoint (PrimeZmodPrimeStruct P)) (z : M.F) (r : ℝ≥0) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s (r • z) ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := primePrimeDef_4 P) (M := M))^[j] ξ) =
      (P : ℝ) ^ j * ConvexMeasureNs1422.convex_measure_le_lem_46 ((primePrimeDef_4 P).up j s) ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hP : (((P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := by
    have := P.2.pos
    positivity
  have hr : r • z = (((P : ℕ) ^ j : ℕ) : ℝ≥0) • ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) := by
    rw [← mul_smul, mul_div_cancel₀ _ hP]
  rw [hr]
  have h := core_arithmetic_prop_lem_2472 (K := PrimeZmodPrimeStruct P) (p := (P : ℕ)) j ξ s ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z)
  rw [core_arithmetic_eq_lem_12456] at h
  exact h

theorem tensor_liouville_eq_lem_944 : (primePrimeDef_4 P).up j ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := artin_galois_eq_lem_1696 (K := PrimeZmodPrimeStruct P) (p := (P : ℕ)) j (0 : PrimeZmodPrimeStruct P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

theorem artin_galois_eq_lem_8842 (a : PrimeZmodPrimeStruct P) :
    (primePrimeDef_4 P).up j (a : OnePoint (PrimeZmodPrimeStruct P)) = ((a ^ ((P : ℕ) ^ j) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact artin_galois_eq_lem_1696 (K := PrimeZmodPrimeStruct P) (p := (P : ℕ)) j a

theorem artin_galois_eq_of_prime_lem : (primePrimeDef_4 P).up j (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct P)) = OnePoint.infty := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact core_arithmetic_eq_lem_17656 (K := PrimeZmodPrimeStruct P) (p := (P : ℕ)) j

theorem finrank_lt_lem_72 {ξ : ConvexMeasureNs1422 (primePrimeDef_4 P) M} (hξ : ξ.ConvexMeasureNs310) :
    ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := primePrimeDef_4 P) (M := M))^[j] ξ).matrix_linear_le_lem_12 = (P : ℝ) ^ j * ξ.matrix_linear_le_lem_12 := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := combinatorics_graph_eq_lem_660 (K := PrimeZmodPrimeStruct P) (p := (P : ℕ)) j hξ
  rw [core_arithmetic_eq_lem_12456] at h
  exact h

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824
