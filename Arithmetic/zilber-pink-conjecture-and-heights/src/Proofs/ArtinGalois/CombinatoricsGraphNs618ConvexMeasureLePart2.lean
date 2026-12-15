module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart33
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem convex_measure_le_lem_3644 {sc : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L} {q val_fld_1148 : ℕ} [NeZero q] [NeZero val_fld_1148] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc β q b) (hc : w.artinGaloisDef_1328 ≤ sc.T) (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc β val_fld_1148 a) (s : ℝ≥0) {Z X : towerBound → convexMeasureDef_696 w.D q}
    {U₀ : towerBound → convexMeasureDef_696 w.D val_fld_1148} (hZU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z U₀)) (hX : MatrixLinearNs1134 X) {τ₀ : ℝ} (h_step_hyp_15398 : τ₀ ≤ 1 / 4)
    (h_step_hyp_10780 : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 β X o ≠ w.artinGaloisDef_1058 β Z o + w.artinGaloisDef_1058 β U₀ o) ≤ τ₀) :
    s * sumIntegralDef sc.n b a - 10000 * s * √sc.T * (sc.e + coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      tensorLiouvilleDef_126 (J.Y X) (s • CoreArithmeticNs896.Y U₀ ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) := by
  rw [← CoreArithmeticNs2318.convex_measure_eq_lem_5054, CoreArithmeticNs2318.convex_measure_eq_lem_5064]
  have key := w.convex_measure_le_of_zmod_lem_46 J hc CoreArithmeticNs896 hZU hX h_step_hyp_15398 h_step_hyp_10780
  have hφ : 0 ≤ coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.polynomial_rings_lt_lem_40.le hφ)
  calc (s : ℝ) * sumIntegralDef sc.n b a - 10000 * s * √sc.T * (sc.e + coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (sumIntegralDef sc.n b a - 1000 * √sc.T * (sc.e + coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * tensorLiouvilleDef_126 (J.Y X) (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) := mul_le_mul_of_nonneg_left key s.2

end AnalyticZeroFree.Field.Quantitative
