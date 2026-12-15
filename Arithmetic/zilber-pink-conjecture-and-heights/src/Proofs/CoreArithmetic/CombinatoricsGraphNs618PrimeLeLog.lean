module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExists12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LatConvexMeasureLat
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure1232

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A}

theorem prime_le_of_log_lem_4 (hA : d.IsLogLePred30 2000) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : PlacedTensorLiouville.MatrixLinearNs370.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : A.M.F, A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs836 y R₀ ∧ d.D y ≤ 2000 * (t * σ + t + 1) ∧
      dist y (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) ≤ 3 ∧
      ∀ P : Nat.Primes, dist (A.primeDef_126 P y) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (A.res P) Z) ≤ 3 := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / t := by positivity
  have hδ₁ : 1 / t ≤ 1 := by rw [div_le_one matrix_linear_exists_lem_1318]; exact ht
  obtain ⟨y₀, hy₀, hd₀, hP₀⟩ := prime_le_of_log_lem (A := A) hA IsConvexMeasureExistsPred82 hσ hδ hδ₁ hH
  obtain ⟨z, N, hf, hN, h_abs_le_hyp_192, -, hD, h_norm_lt_hyp_44⟩ := abs_exists_lem_426 hA hy₀ ht
  have diff_on_diff_exists_lem_8 : σ / (1 / t) = σ * t := by field_simp
  rw [diff_on_diff_exists_lem_8] at h_abs_le_hyp_192
  have h_le_hyp_11796 : N ≤ R₀ := by
    have : (N : ℝ) ≤ R₀ := by nlinarith
    exact_mod_cast this
  have h_ne_hyp_304 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ matrix_linear_exists_lem_1318.le
  have matrix_linear_le_lem_796 : t * (1 / t) = 1 := by field_simp
  have primeSpectrumIdealPrimeDef : dist (t.toNNReal • y₀) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) ≤ 1 := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_ne_hyp_304]
    calc t * dist y₀ (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hd₀ matrix_linear_exists_lem_1318.le
      _ = 1 := matrix_linear_le_lem_796
  refine ⟨z, hf, hN.mono h_le_hyp_11796, ?_, ?_, fun P => ?_⟩
  · nlinarith
  · calc dist z (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z)
          ≤ dist z (t.toNNReal • y₀) + dist (t.toNNReal • y₀) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) :=
            dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h_norm_lt_hyp_44 primeSpectrumIdealPrimeDef
      _ = 3 := by norm_num
  · have h1 : dist (A.primeDef_126 P z) (A.primeDef_126 P (t.toNNReal • y₀)) ≤ 2 := by
      have := (MatrixLinearNs110.convex_measure_le_lem_2554 P).dist_le_mul z (t.toNNReal • y₀)
      simp only [NNReal.coe_one, one_mul] at this
      linarith
    have h2 : dist (A.primeDef_126 P (t.toNNReal • y₀)) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (A.res P) Z) ≤ 1 := by
      rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_ne_hyp_304]
      calc t * dist (A.primeDef_126 P y₀) (IsMvpolyPolyIdealEqZeroPred12 (A.res P) Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left (hP₀ P) matrix_linear_exists_lem_1318.le
        _ = 1 := matrix_linear_le_lem_796
    calc dist (A.primeDef_126 P z) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (A.res P) Z)
          ≤ dist (A.primeDef_126 P z) (A.primeDef_126 P (t.toNNReal • y₀)) +
            dist (A.primeDef_126 P (t.toNNReal • y₀)) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (A.res P) Z) := dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h1 h2
      _ = 3 := by norm_num

end AnalyticZeroFree
