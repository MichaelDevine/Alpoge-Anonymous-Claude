import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs186CoreArithmetic2Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

namespace CoreArithmeticNs2574

theorem core_arithmetic_eq_lem_21486 {F' : Type} [Field F'] (B : ConvexMeasureNs210 F') (g : SchemesCurvesNs400)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.matrix_linear_eq_lem_120 g (FilteredRingGrading.propIndicator S) = FilteredRingGrading.propIndicator S := by
  refine FilteredRingGrading.ext (funext fun c => ?_)
  rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, FilteredRingGrading.convex_measure_le_lem_1502]
  split_ifs
  · simp
  · exact hS
  · simp

theorem core_arithmetic_le_lem_3908 {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) {α : Type} (x : ArtinGaloisJoinNs α)
    (log_height_finrank_log_le_lem_8 : absDef_456 x ≤ K.Q) :
    (absDef_456 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
  have hsz' : (absDef_456 x : ℝ) ≤ K.Q := by exact_mod_cast log_height_finrank_log_le_lem_8
  have e₁ : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (hK.core_arithmetic_le_lem_4584 32) (hK.core_arithmetic_le_lem_48 (by norm_num))
  have e₂ : (absDef_456 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤
      (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
    calc (absDef_456 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60)
        ≤ (absDef_456 x : ℝ) * (2 / (K.Q : ℝ) ^ 32) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [show (2 : ℝ) / (K.Q : ℝ) ^ 32 = 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 32 by ring]
          linarith
      _ ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right hsz' (by positivity)
  have e₃ : (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) = 2 / (K.Q : ℝ) ^ 31 := hK.core_arithmetic_eq_lem_16542 2 rfl
  have e₄ : 100 * (1 / (K.Q : ℝ) ^ 31) ≤ 1 / (K.Q : ℝ) ^ 30 :=
    hK.core_arithmetic_le_lem_16 zero_le_one (by norm_num)
  have e₅ : (1 / (K.Q : ℝ) ^ 15) ^ 2 = 1 / (K.Q : ℝ) ^ 30 := by
    rw [div_pow, one_pow, ← pow_mul]
  have e₆ : (2 : ℝ) / (K.Q : ℝ) ^ 31 = 2 * (1 / (K.Q : ℝ) ^ 31) := by ring
  have h_lt_hyp_1312 : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 31 := one_div_pos.2 (hK.core_arithmetic_le_lem_4584 31)
  rw [e₅]
  linarith

end CoreArithmeticNs2574

open CoreArithmeticNs2574 in
theorem core_arithmetic_eq_lem_14950 : IsCoreArithmeticEqPred934 := by
  intro _ fix val_fld_5810 val_fld_5406 A n ι _ _ K dep τ a hK hS V x hx log_height_finrank_log_le_lem_8
  have hat : x.CoreArithmeticNs186 fun i => a.MatrixLinearNs310 (V.val i) (V.coreArithmeticDef_826 i) (1 / (K.Q : ℝ) ^ 32) 3 :=
    ArtinGaloisJoinNs.CoreArithmeticNs186.mono (fun i hi => ((val_fld_5406 a hK hS V).2 i hi).1) hx
  have hc : absDef_456 x * (3 + 1) ≤ K.Q ^ 9 := by
    have h₁ := hK.core_arithmetic_le_lem_4868 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at h₁
    generalize K.Q ^ 9 = M at h₁ ⊢
    omega
  have hc' : ((absDef_456 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨h_step_hyp_38392, IsPolyCoeffNatDegLePred6, B, hB, h_step_hyp_56812⟩ := (val_fld_5810 a hK hS).1 V.val V.coreArithmeticDef_826 _ _ x hat hc
  have hfix : IsCoreArithmeticMemPred4 (K := K) (dep := dep) fun P E => x.eval fun i => V.coreArithmeticDef_826 i P E :=
    (fix K dep).2 V.coreArithmeticDef_826 x fun i => (fix K dep).1 _ _ _ _
  have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.finrank_le_lem_336
  refine ⟨h_step_hyp_38392, ?_, fun N => ⟨B, hB.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc' hK.core_arithmetic_le_lem_5734) hdim), fun P hP h_le_hyp_15198 E hE => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hc' hK.core_arithmetic_le_lem_4090.le
    linarith
  have hd := h_step_hyp_56812 P hP h_le_hyp_15198
  refine ⟨(N : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval fun i => V.coreArithmeticDef_826 i P E), fun h hh => ?_, ?_⟩
  · change (A.tensor_liouville_le_lem_2 P).matrix_linear_eq_lem_120 h _ = _
    rw [ConvexMeasureNs210.convex_measure_eq_lem_4068, core_arithmetic_eq_lem_21486 _ h (hfix P hP E hE.1 h hh)]
  · rw [ConvexMeasureReductionNs.convex_measure_eq_lem_6320, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, ConvexMeasureReductionNs.convex_measure_eq_lem_192, NNReal.coe_natCast, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    have key : dist (FilteredRingGrading.propIndicator (A.zmodZmodDef P (x.eval V.val))) (FilteredRingGrading.propIndicator (x.eval fun i => V.coreArithmeticDef_826 i P E)) ^ 2
        ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
      rw [PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186.tendsto_lt_lem_4]
      exact (hd E hE).trans (core_arithmetic_le_lem_3908 hK x log_height_finrank_log_le_lem_8)
    have h₀ : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 15 := (one_div_pos.2 (hK.core_arithmetic_le_lem_4584 15)).le
    have h₁ := dist_nonneg (x := FilteredRingGrading.propIndicator (A.zmodZmodDef P (x.eval V.val)))
      (y := FilteredRingGrading.propIndicator (x.eval fun i => V.coreArithmeticDef_826 i P E))
    generalize (1 : ℝ) / (K.Q : ℝ) ^ 15 = r at key h₀ ⊢
    generalize dist (FilteredRingGrading.propIndicator (A.zmodZmodDef P (x.eval V.val)))
      (FilteredRingGrading.propIndicator (x.eval fun i => V.coreArithmeticDef_826 i P E)) = δ at key h₁ ⊢
    nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
