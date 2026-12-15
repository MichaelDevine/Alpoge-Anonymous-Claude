module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleHomConvexMeasureEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

abbrev ConvexMeasureNs1422 (Λ : ConvexMeasureNs412 K) (M : ConvexMeasureNs826.{0} K) := FilteredRingGrading (ConvexMeasureNs1758 Λ M)

namespace ConvexMeasureNs1422
def convex_measure_eq_lem_120 (ξ : ConvexMeasureNs1422 Λ M) (s : OnePoint K) : M.F := FilteredRingGrading.convex_measure_prop_lem_10 (ConvexMeasureNs1758.ev s) (ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 s) (ConvexMeasureNs1758.convex_measure_eq_lem_468 s) ξ
theorem convex_measure_eq_lem_332 (S : M.Sub Unit) : val (ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S) = val S := rfl
def IsAbelianHeightsLePred24 (Λ : ConvexMeasureNs412 K) (z : M.F) : ConvexMeasureNs1422 Λ M :=
  FilteredRingGrading.convex_measure_prop_lem_10 (⟨ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ, OrderHomClass.mono (ConvexMeasureNs1758.convexMeasureDef_782 Λ M)⟩ : M.Sub Unit →o ConvexMeasureNs1758 Λ M) convex_measure_eq_lem_332 ConvexMeasureNs1758.convex_measure_eq_lem_700 z
def convex_measure_le_lem_46 (s : OnePoint K) (z : M.F) (ξ : ConvexMeasureNs1422 Λ M) : ℝ := FilteredRingGrading.integralDef_30 (ConvexMeasureNs1758.convex_measure_le_lem_46 s z) ξ
def PolynomialRingsNs64 (ξ : ConvexMeasureNs1422 Λ M) : ℝ≥0∞ := ∫⁻ a, ConvexMeasureNs1758.matrix_linear_le_lem_12 (ξ.step a)
def ConvexMeasureNs310 (ξ : ConvexMeasureNs1422 Λ M) : Prop := ξ.PolynomialRingsNs64 ≠ ∞
def matrix_linear_le_lem_12 (ξ : ConvexMeasureNs1422 Λ M) : ℝ := ξ.PolynomialRingsNs64.toReal
def PolynomialRingsLemmasNs (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (ξ : ConvexMeasureNs1422 Λ M) : ℝ := ∑ v ∈ N, convex_measure_le_lem_46 v (z v) ξ - ξ.matrix_linear_le_lem_12
def hom {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (ξ : ConvexMeasureNs1422 Λ M) : ConvexMeasureNs1422 Λ N :=
  FilteredRingGrading.convex_measure_prop_lem_10 (ConvexMeasureNs1758.hom φ hφ) (ConvexMeasureNs1758.convex_measure_eq_lem_6240 φ hφ) (ConvexMeasureNs1758.convex_measure_eq_lem_3114 φ hφ) ξ
def artin_galois_eq_zero_of_mvpoly_poly_lem_20 [DecidableEq K] (γ : GL (Fin 2) K) (ξ : ConvexMeasureNs1422 Λ M) : ConvexMeasureNs1422 Λ M :=
  FilteredRingGrading.convex_measure_prop_lem_10 (ConvexMeasureNs1758.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).toOrderEmbedding.toOrderHom (ConvexMeasureNs1758.convex_measure_eq_lem_2806 γ) (ConvexMeasureNs1758.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).map_top ξ
def convexMeasureDef_12 (ξ : ConvexMeasureNs1422 Λ M) : ConvexMeasureNs1422 Λ M := FilteredRingGrading.convex_measure_prop_lem_10 ConvexMeasureNs1758.convexMeasureDef_12.toOrderEmbedding.toOrderHom ConvexMeasureNs1758.convex_measure_eq_lem_1388 ConvexMeasureNs1758.convexMeasureDef_12.map_top ξ
def core_arithmetic_le_of_poly_lem_2 {N : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (ξ : ConvexMeasureNs1422 Λ M) : ConvexMeasureNs1422 Λ N :=
  FilteredRingGrading.convex_measure_prop_lem_10 (ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 d) (ConvexMeasureNs1758.convex_measure_eq_lem_3512 d) (ConvexMeasureNs1758.tendsto_eq_lem_520 d) ξ
end ConvexMeasureNs1422
theorem CoreArithmeticNs2430.convex_measure_eq_lem_3684 (c : CoreArithmeticNs2430 M) (Λ : ConvexMeasureNs412 K) (f : ℕ) : ConvexMeasureRingNs fun a => ConvexMeasureNs1758.gen Λ f (c.step a) (c.deg a) := by
  have const : ∀ a S, c.step a = MatrixLinearNs1896.const S → ConvexMeasureNs1758.gen Λ f (c.step a) (c.deg a) = ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S := fun a S h =>
    ConvexMeasureNs1758.ext fun s => (congrArg (fun 𝔟 => MatrixLinearNs1896.at 𝔟 Λ f s) h).trans (MatrixLinearNs1896.convex_measure_eq_lem_1444 S _)
  refine ConvexMeasureRingNs.convex_measure_prop_lem_4 (fun a b h s => MatrixLinearNs1896.mono_le_lem_2 (c.anti h) _) (fun a => ?_)
    (c.low.imp fun a h => (const a _ h).trans ConvexMeasureNs1758.convex_measure_eq_lem_700) (c.high.imp fun a h => (const a _ h).trans ConvexMeasureNs1758.convex_measure_eq_lem_7616)
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun b hb => ConvexMeasureNs1758.ext fun s => congrArg (fun 𝔟 => MatrixLinearNs1896.at 𝔟 Λ f s) (h b hb)⟩
def CoreArithmeticNs2430.convexMeasureDef_74 (c : CoreArithmeticNs2430 M) (Λ : ConvexMeasureNs412 K) (f : ℕ) : ConvexMeasureNs1422 Λ M := (c.convex_measure_eq_lem_3684 Λ f).convexMeasureDef_370

end ConvexMeasureNs2026
end PlacedTensorLiouville
