import Proofs.MatrixLinear.WCoreArithmeticNs4008
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.W
open Matrix Complex Filter Topology
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4)
variable (D : PolynomialRingsNs280)
def CoreArithmeticNs3128 : Prop := ∀ n, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 16) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ D : PolynomialRingsNs280, D.n ≤ n → ∀ t k f (r : ℝ), CoreArithmeticNs1730 D t → t * t = 1 → D.ComplexAnalyticNs154 f → 0 < k → 0 ≤ r →
  (∀ y ∈ SchemesCurvesNs450 D t, norm_integral_eq_of_measurable_lem D k f y ≤ 1) → ∀ x ∈ SchemesCurvesNs450 D t, ∀ y ∈ SchemesCurvesNs450 D t, ConvexMeasureGenNs D r x y → |norm_integral_eq_of_measurable_lem D k f x - norm_integral_eq_of_measurable_lem D k f y| ≤ c * k * r
theorem CoreArithmeticNs3128.core_arithmetic_eq_lem_15082 : CoreArithmeticNs3128  → IsAnalyticNormLePred  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance CoreArithmeticNs3128.coe : Coe (CoreArithmeticNs3128 ) (IsAnalyticNormLePred ) := ⟨CoreArithmeticNs3128.core_arithmetic_eq_lem_15082⟩
end PureShimura.W
