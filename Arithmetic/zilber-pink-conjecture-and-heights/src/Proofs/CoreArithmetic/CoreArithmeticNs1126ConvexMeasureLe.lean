import Proofs.CoreArithmetic.CoreArithmeticNs1126CoreArithmeticNs710
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart5
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMemIntegralPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs2800
variable {A : ConvexMeasureReductionNs}

theorem convex_measure_le_lem_1914 (good : CoreArithmeticNs710) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}
    (h : ∀ j, A.ConvexMeasureNs104 (Y j) ∧ A.ConvexMeasureNs104 (Z j)) (i : ℤ) : ConvexMeasureNs1974.CoreArithmeticNs3170 (convexMeasureDef_754 r Y Z i) := by
  have coeff_ne_zero_of_val_lem : (Finset.Icc (-(r : ℤ)) r).Nonempty := Finset.nonempty_Icc.2 (by omega)
  unfold convexMeasureDef_754 WittSubspaceNs50.conv
  rw [← Finset.sup'_eq_sup coeff_ne_zero_of_val_lem]
  exact Finset.sup'_induction coeff_ne_zero_of_val_lem _ (fun a ha b hb => ((good A).2 a b ha hb).1)
    fun j _ => ((good A).2 _ _ ((good A).1 _ (h j).1) ((good A).1 _ (h (i - j)).2)).2.1

theorem has_sum_sum_mem_of_log_prime_lem (good : CoreArithmeticNs710) (IsConvexMeasureLePred64 : ConvexMeasureNs356) {y z : A.M.F} {δ R : ℝ} (hδ : 0 < δ)
    (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.B.suppSumDef ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((convexMeasureDef_754 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((convex_measure_le_lem_1914 good (fun _ => ⟨polynomial_rings_eq_lem_7266.2 _, abelianHeightsDef_16.2 _⟩) i).fin.convex_measure_eq_of_log_prime_lem
    hw).hasSum).mul_left δ).congr_fun fun ℓ => ?_
  rw [IsConvexMeasureLePred64 A ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

end CoreArithmeticNs2800

open CoreArithmeticNs2800 in
theorem core_arithmetic_eq_lem_15704 (good : CoreArithmeticNs710) (core_arithmetic_le_of_log_card_lem : IsLogPrimeAbsEqZeroPred) (IsConvexMeasureLePred64 : ConvexMeasureNs356) : CoreArithmeticNs2800 := by
  intro A y z δ R hδ hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz χ h₀ w c hw e he hχ
  obtain ⟨hY, hy'⟩ := hy.convex_measure_eq_lem_4710 hδ le_rfl
  obtain ⟨IsConvexMeasureExistsPred82, hz'⟩ := hz.convex_measure_eq_lem_4710 hδ le_rfl
  obtain ⟨q, hq, h_card_hyp_132⟩ := log_le_lem_1050 ((one_le_div hδ).2 hR)
  have h_exists_hyp_160 := core_arithmetic_le_of_log_card_lem A hY IsConvexMeasureExistsPred82 hq (hy'.trans hz'.symm) (fun _ => ⟨polynomial_rings_eq_lem_7266.2 _, abelianHeightsDef_16.2 _⟩) χ h₀ hw hχ
  have hcomp : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have h_eq_hyp_2648 := mul_le_mul_of_nonneg_left h_exists_hyp_160 hδ.le
  simp only [(has_sum_sum_mem_of_log_prime_lem good IsConvexMeasureLePred64 hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz hw).tsum_eq, hy.convex_measure_prop_lem_1492 hδ hz]
  simp only [WittSubspaceNs50.conv, mul_sub, mul_add] at h_eq_hyp_2648
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126
