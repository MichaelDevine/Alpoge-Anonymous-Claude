module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart47
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe656
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_le_of_log_disjoint_lem {artinGaloisDef_1328 : ℝ} {m0 : ℕ} (hL : CoreArithmeticNs134 h artinGaloisDef_1328 m0) {y : h.W.M.F} {R B δ : ℝ} {I I₀ : Finset CombinatoricsGraphNs16}
    (hy : h.IsRat y R B) (hI : ConvexMeasureConeNs26 I y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) :
    ∃ (y' : h.W.M.F) (J : Finset CombinatoricsGraphNs16), Disjoint J I₀ ∧ h.ConvexMeasureReductionNs2 y' ∧ ConvexMeasureNs1194 y' δ (artinGaloisDef_1328 * R + 2) ∧
      ConvexMeasureConeNs26 (I ∪ J) y' ∧ norm_integral_eq_of_measurable_lem (absDef_564 y') ≤ 3 * δ ∧ dist y' y ≤ artinGaloisDef_1328 * norm_integral_eq_of_measurable_lem (absDef_564 y) + 3 * δ ∧
      h.height_2 y' ≤ B + artinGaloisDef_1328 * R * Real.log (2 * R / δ) ∧
      ∀ ν : h.ConvexMeasureNs, h.logSumDef_14 ν y' ≤ h.logSumDef_14 ν y + artinGaloisDef_1328 * R * Real.log (2 * R / δ) +
        (artinGaloisDef_1328 * norm_integral_eq_of_measurable_lem (absDef_564 y) + 3 * δ) * h.logSumDef_12 ν := by
  obtain ⟨y₁, J, matrix_eq_zero_lem_168, hI₁, hr₁, hd₁, hp₁, h_le_hyp_11480⟩ := hL.val_fld_1874 y R B δ I I₀ hy hI hR hδ hδ1
  obtain ⟨w, h_step_hyp_40286, h_mem_hyp_3364, hwI, h_step_hyp_18508, h_deriv_hyp_20⟩ :=
    ArtinGaloisNs1232.artin_galois_le_lem_700 h.toExt (R' := artinGaloisDef_1328 * R + 2) hδ hr₁.fin hr₁.range (by linarith) hI₁
  refine ⟨w, J, matrix_eq_zero_lem_168, h_step_hyp_40286, h_mem_hyp_3364, hwI, ?_, ?_, ?_, ?_⟩
  · have := ConvexMeasureNs1908.convex_measure_le_lem_900 w y₁
    linarith
  · have := dist_triangle w y₁ y
    linarith
  · have := hr₁.ht
    exact h_step_hyp_18508.trans this
  · intro ν
    have primeSpectrumIdealPrimeDef := artin_galois_le_lem_3294 h ν
    have hb := abs_le_lem_2020 h ν w y₁
    have h_le_hyp_2874 : h.logSumDef_14 ν w = h.height_2 w - zmodDef_96 ν w := rfl
    have h_step_hyp_13630 : h.logSumDef_14 ν y₁ = h.height_2 y₁ - zmodDef_96 ν y₁ := rfl
    have hb' := (abs_le.mp hb).1
    have h1 : dist w y₁ * h.logSumDef_12 ν ≤ 2 * δ * h.logSumDef_12 ν :=
      mul_le_mul_of_nonneg_right h_deriv_hyp_20 primeSpectrumIdealPrimeDef
    have h2 : dist y₁ y * h.logSumDef_12 ν ≤ (artinGaloisDef_1328 * norm_integral_eq_of_measurable_lem (absDef_564 y) + δ) * h.logSumDef_12 ν :=
      mul_le_mul_of_nonneg_right hd₁ primeSpectrumIdealPrimeDef
    have h3 := h_le_hyp_11480 ν
    rw [h_le_hyp_2874]
    nlinarith

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
