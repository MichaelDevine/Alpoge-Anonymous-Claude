import Proofs.ConvexMeasure.CoreArithmeticNs3740CoreArithmeticNs42
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearPred4
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open MeasureTheory Filter Topology RealInnerProductSpace
section
variable (D : PolynomialRingsNs280) {r : ℕ} [Fact r.Prime]
end
def ConvexMeasureNs246 : Prop := IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 32)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => ∃ (p : ℕ → IsPolynomialRingsEqPred490 D.n ℝ) (m : ℕ → ℕ), (∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ i, 0 < m i ∧ ConvexMeasureGenNs D 1 (arithmeticAction γ y) (p i)) ∧
  (∀ i, p i ∈ D.X ∧ ∀ y, ConvexMeasureGenNs D 1 y (p i) → m i ≤ {γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 | ConvexMeasureGenNs D c (arithmeticAction γ y) (p i)}.encard) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ (X + 2) ^ c
theorem ConvexMeasureNs246.core_arithmetic_eq_lem_15082 : ConvexMeasureNs246  → IsConvexMeasureExistsPred56  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance ConvexMeasureNs246.coe : Coe (ConvexMeasureNs246 ) (IsConvexMeasureExistsPred56 ) := ⟨ConvexMeasureNs246.core_arithmetic_eq_lem_15082⟩
end PureShimura.CoreArithmeticNs3740
