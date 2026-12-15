module
public import Proofs.CoreArithmetic.MatrixLinearNs760MatrixCoeff10
public import Proofs.CoreArithmetic.CoreArithmeticNs3024CoreArithmeticCoprime
public import Proofs.ConvexMeasure.ConvexMeasureNs1838ConvexMeasureEq

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.MatrixLinearNs760
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {F G : K[X]} {𝔟 : MatrixLinearNs1896 M}

theorem core_arithmetic_le_of_coprime_lem (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128) (s : OnePoint K) (z : M.F) :
    (valPrimeSpectrumDef_6 s (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G s) F G) : ℝ) * 𝔟.convex_measure_le_lem_46 (matrixDef_26 (coeffDef_78 F G s)) z ≤
      (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).convex_measure_le_lem_46 (matrixDef_26 s)
        ((valPrimeSpectrumDef_6 s (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G s) F G) : ℝ≥0) • z) := by
  exact CoreArithmeticNs3024.core_arithmetic_prop_of_coprime_lem_8
    (fun _ _ _ hFG hδ h_eq_hyp_258 hψ z => ConvexMeasureNs1838.convex_measure_le_of_coprime_lem hFG hδ h_eq_hyp_258 hψ z) hFG hδ h_eq_hyp_258 s z

end ArtinDedekindLSeries.MatrixLinearNs760
