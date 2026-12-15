import Proofs.WittSubspace.WittSubspaceWeightsNs4CoreArithmeticEchelon
import Proofs.CoreArithmetic.CoreArithmeticNs588AbelianHeights36
import Proofs.CoreArithmetic.CoreArithmeticNs1240CoeffNormNe
import Proofs.CoreArithmetic.CoreArithmeticNs2756NormNeZero
import Proofs.CoreArithmetic.CoreArithmeticNs2292NormLeSum

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4

open Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CoreArithmeticNs2700 CoreArithmeticNs588
open ConvexMeasureNs1032.CoreArithmeticNs1096.CoreArithmeticNs2756 ConvexMeasureNs1032.CoreArithmeticNs1096.CoreArithmeticNs2292

private def IsNormNeZeroPred14 (s : ℂ) : coreArithmeticDef_76 →ₐ[ℂ] ℂ :=
  if h : s ≠ 0 ∧ ‖s‖ < 1 then IsMvpolyPolyMemPred6 s h.1 h.2 else IsMvpolyPolyMemPred6 (1 / 2) (by norm_num) (by norm_num)

private lemma core_arithmetic_eq_lem_15462 {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1 \ {0}) (y : coreArithmeticDef_76) :
    IsNormNeZeroPred14 s y = abelianHeightsDef_36 y.1 s := by
  have h : s ≠ 0 ∧ ‖s‖ < 1 := ⟨hs.2, mem_ball_zero_iff.mp hs.1⟩
  simp [IsNormNeZeroPred14, h.1, h.2, core_arithmetic_eq_of_norm_lem]

theorem core_arithmetic_eq_lem_9478 : CoreArithmeticNs1096 := by
  refine ⟨coreArithmeticDef_76, IsNormNeZeroPred14, fun f hf => core_arithmetic_prop_of_coeff_norm_lem f hf,
    fun f hf ⟨c, hc, hc0, hcf⟩ => core_arithmetic_mem_lem_948 hf hc hc0 hcf, fun f => ?_⟩
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  refine ⟨fun s hs => ?_, ?_, fun core_arithmetic_eq_zero_lem_46 => ?_, fun hneg => ?_⟩
  · rw [core_arithmetic_eq_lem_15462 hs]
    exact (f.2 s hs.2 (mem_ball_zero_iff.mp hs.1)).of_norm.hasSum
  · refine ⟨⟨LaurentSeries.derivative ℂ f.1, fun s hs hs1 => CoreArithmeticNs1240.deriv_coeff_norm_eq_lem f.2 hs hs1⟩,
      rfl, fun s hs => ?_⟩
    rw [core_arithmetic_eq_lem_15462 hs]
    have hd := CoreArithmeticNs1240.has_deriv_deriv_eq_of_norm_lem f.2 hs.2 (mem_ball_zero_iff.mp hs.1)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hs] with t ht
    exact core_arithmetic_eq_lem_15462 ht f
  · have coeff_ne_zero_of_val_lem : f.1 ≠ 0 := fun h => core_arithmetic_eq_zero_lem_46 (Subtype.ext h)
    refine (abs_eq_zero_lem_194 f.2 coeff_ne_zero_of_val_lem).mono ?_
    rintro s ⟨hs, hs0⟩
    refine ⟨hs, ?_⟩
    rw [← core_arithmetic_eq_lem_15462 hs f]
    exact hs0
  · refine (diff_on_diff_coeff_prop_lem f.2 hneg).congr fun s hs => ?_
    by_cases h0 : s = 0
    · subst h0
      simp
    · rw [Function.update_of_ne h0, Function.update_of_ne h0]
      exact core_arithmetic_eq_lem_15462 ⟨hs, h0⟩ f

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4
