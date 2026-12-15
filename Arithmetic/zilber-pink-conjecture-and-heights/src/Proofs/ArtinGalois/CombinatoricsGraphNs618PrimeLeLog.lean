module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExists12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsExists114
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasure1232
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_le_of_log_lem_4 (w : CombinatoricsGraphNs232 L) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : PlacedTensorLiouville.MatrixLinearNs370.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : w.W.M.F, w.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs836 y R₀ ∧ w.height_2 y ≤ w.artinGaloisDef_1328 * (t * σ + t + 1) ∧
      dist y (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 3 ∧
      (∀ p : CoreArithmeticNs226 L, dist (w.primeDef_126 p y) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) Z) ≤ 3) ∧
      ∀ P ∈ w.IsMultiplicativeSpectrumPoint, dist (w.zmodZmodDef P y) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤ 3 := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / t := by positivity
  have hδ₁ : 1 / t ≤ 1 := by rw [div_le_one matrix_linear_exists_lem_1318]; exact ht
  obtain ⟨y₀, hy₀, hd₀, -⟩ := prime_le_of_log_lem w IsConvexMeasureExistsPred82 hσ hδ hδ₁ hH
  obtain ⟨z, N, hf, hN, h_abs_le_hyp_192, -, hD, h_norm_lt_hyp_44⟩ := abs_exists_lem_426 w hy₀ ht
  have diff_on_diff_exists_lem_8 : σ / (1 / t) = σ * t := by field_simp
  rw [diff_on_diff_exists_lem_8] at h_abs_le_hyp_192
  have h_le_hyp_11796 : N ≤ R₀ := by
    have : (N : ℝ) ≤ R₀ := by nlinarith
    exact_mod_cast this
  have h_ne_hyp_304 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ matrix_linear_exists_lem_1318.le
  have matrix_linear_le_lem_796 : t * (1 / t) = 1 := by field_simp
  have prop_fld_2202 : (0 : ℝ) ≤ w.artinGaloisDef_1328 := le_trans (Nat.cast_nonneg _) w.val_fld_6436.convex_measure_le_lem_1108
  have primeSpectrumIdealPrimeDef : dist (t.toNNReal • y₀) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 1 := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_ne_hyp_304]
    calc t * dist y₀ (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hd₀ matrix_linear_exists_lem_1318.le
      _ = 1 := matrix_linear_le_lem_796
  have h_step_hyp_18170 : ∀ p : CoreArithmeticNs226 L, dist (w.primeDef_126 p z) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) Z) ≤ 3 := by
    intro p
    have h1 : dist (w.primeDef_126 p z) (w.primeDef_126 p (t.toNNReal • y₀)) ≤ 2 :=
      (AnalyticZeroFree.Field.ConvexMeasureReductionNs.convex_measure_le_lem_2554 w.toConvexMeasureReductionNs p z (t.toNNReal • y₀)).trans h_norm_lt_hyp_44
    have hF : w.primeDef_126 p (IsMvpolyPolyIdealEqZeroPred12 w.W Z) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) Z :=
      AnalyticZeroFree.Field.ConvexMeasureReductionNs.witt_subspace_eq_of_prime_lem_82 w.toConvexMeasureReductionNs p _ (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82)
    have h2 : dist (w.primeDef_126 p (t.toNNReal • y₀)) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) Z) ≤ 1 := by
      have hs : w.primeDef_126 p (t.toNNReal • y₀) = t.toNNReal • w.primeDef_126 p y₀ := CoreArithmeticNs2216.convex_measure_eq_lem_6320 _ _ _
      rw [hs, ← hF, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_ne_hyp_304]
      calc t * dist (w.primeDef_126 p y₀) (w.primeDef_126 p (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ≤ t * (1 / t) :=
            mul_le_mul_of_nonneg_left ((AnalyticZeroFree.Field.ConvexMeasureReductionNs.convex_measure_le_lem_2554 w.toConvexMeasureReductionNs p _ _).trans hd₀) matrix_linear_exists_lem_1318.le
        _ = 1 := matrix_linear_le_lem_796
    calc dist (w.primeDef_126 p z) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) Z)
          ≤ dist (w.primeDef_126 p z) (w.primeDef_126 p (t.toNNReal • y₀)) +
            dist (w.primeDef_126 p (t.toNNReal • y₀)) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) Z) := dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h1 h2
      _ = 3 := by norm_num
  refine ⟨z, hf, hN.mono h_le_hyp_11796, ?_, ?_, h_step_hyp_18170, fun P hP => ?_⟩
  · calc w.height_2 z ≤ t * (w.artinGaloisDef_1328 * (σ + 1)) := hD
      _ ≤ w.artinGaloisDef_1328 * (t * σ + t + 1) := by nlinarith
  · calc dist z (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z)
          ≤ dist z (t.toNNReal • y₀) + dist (t.toNNReal • y₀) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) :=
            dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h_norm_lt_hyp_44 primeSpectrumIdealPrimeDef
      _ = 3 := by norm_num
  · rw [CombinatoricsGraphNs232.artin_galois_eq_of_prime_lem_52 w hP]
    exact h_step_hyp_18170 (w.convexMeasureDef_482 P hP)

end AnalyticZeroFree.Field.Quantitative
