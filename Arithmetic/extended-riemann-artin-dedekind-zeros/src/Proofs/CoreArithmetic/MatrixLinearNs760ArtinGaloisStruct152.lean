module
public import Proofs.ConvexMeasure.MatrixLinearNs760ConvexMeasureEq

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.MatrixLinearNs760
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}

theorem ArtinGaloisStruct152 (f g : (ZMod p)[X]) (hfg : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g) {ξ : CurveReduction p M}
    (hξ : ξ.ConvexMeasureNs310) :
    ∃ η : CurveReduction p M, η.ConvexMeasureNs310 ∧ (∀ s, η.convex_measure_eq_lem_120 s = ξ.convex_measure_eq_lem_120 (zmodZmodDef_8 f g s)) ∧ η.matrix_linear_le_lem_12 ≤ natDegDef_16 f g * ξ.matrix_linear_le_lem_12 ∧
      (∀ (s : OnePoint (AlgClosureLoc6 p)) (z : M.F),
        (IsZmodExistsPred14 f g s : ℝ) * ConvexMeasureNs1422.convex_measure_le_lem_46 (zmodZmodDef_8 f g s) z ξ ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s ((IsZmodExistsPred14 f g s : ℝ≥0) • z) η) ∧
      (∀ u : M.F, tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η = tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) ξ) ∧ norm_integral_eq_of_measurable_lem η = norm_integral_eq_of_measurable_lem ξ :=
  ⟨coprimeDef_4 f g hfg hδ ξ, convex_measure_le_lem_258 f g hfg hδ hξ, convex_measure_eq_lem_3008 f g hfg hδ ξ, convex_measure_le_lem_3778 f g hfg hδ hξ,
    convex_measure_le_lem_468 f g hfg hδ hξ, convex_measure_eq_lem_5338 f g hfg hδ ξ, convex_measure_eq_lem_1148 f g hfg hδ ξ⟩

end ArtinDedekindLSeries.MatrixLinearNs760
