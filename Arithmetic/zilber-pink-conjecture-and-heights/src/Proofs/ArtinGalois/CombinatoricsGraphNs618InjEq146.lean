module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearLePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe52
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville AnalyticZeroFree.Field
namespace ArtinGaloisNs2396

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem inj_eq_lem_146 (k : ℕ) : Function.Injective fun v : Fin k => ((MatrixLinearNs370.ConvexMeasureNs64.coreArithmeticDef_22 k v : ℤ) : L) := by
  intro a b h
  simp only [MatrixLinearNs370.ConvexMeasureNs64.coreArithmeticDef_22, Int.cast_neg, Int.cast_natCast, neg_inj, Nat.cast_inj] at h
  exact Fin.ext h

def artinGaloisDef_338 (w : CombinatoricsGraphNs232 L) {k : ℕ} (hk : 1 ≤ k) (z : Fin k → w.W.M.F) (R : ℕ) (hf : ∀ v, w.ConvexMeasureReductionNs2 (z v))
    (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R) : w.ArtinGaloisNs1830 k where
  toData2 := MatrixLinearNs370.ConvexMeasureNs64.injDef_72 (inj_eq_lem_146 k) z R hz
  submoduleZmodDef_2 v := !![1, ((v : ℕ) : 𝓞 L); 0, 1]
  cast v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [MatrixLinearNs370.ConvexMeasureNs64.injDef_72, matrixMatrixDef_262, toF]
  one v := by simp [Matrix.det_fin_two]
  fin := hf
  H := k
  one_le := hk
  bound v i j := by
    have core_arithmetic_eq_lem_15176 : ((v : ℕ) : ℝ) ≤ k := by exact_mod_cast v.2.le
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    fin_cases i <;> fin_cases j
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hk')
    · simpa using (show NumberField.house ((((v : ℕ) : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using core_arithmetic_eq_lem_15176)
    · simpa using (show NumberField.house (((0 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simp)
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hk')

theorem sum_eq_lem_362 (w : CombinatoricsGraphNs232 L) {k : ℕ} (E : w.ArtinGaloisNs1830 k) (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) :
    w.ConvexMeasureReductionNs2 (E.convex_measure_eq_lem_120 ((Q : L), 1)) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 ((Q : L), 1)) E.PolynomialRingsNs1248 ∧
      (E.convex_measure_eq_lem_120 ((Q : L), 1)).integrable_integral_eq_of_tendsto_lem = ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem := by
  have hoff : E.MatrixLinearNs2764 ((Q : L), 1) := ConvexMeasureNs2022.convex_measure_prop_lem_1668 w.toConvexMeasureReductionNs E hg hQ
  have hp0 : ((Q : L), (1 : L)) ≠ 0 := hoff.1
  refine ⟨ArtinGaloisNs2854.witt_subspace_eq_lem_3204 w.toConvexMeasureReductionNs E hoff, ?_, ?_⟩
  · rw [← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ hoff]; exact ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 _ hp0
  · rw [← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ hoff]; exact ConvexMeasureNs2026.Data2.sum_eq_lem_2154 _ hp0

theorem log_le_lem_318 (w : CombinatoricsGraphNs232 L) {k : ℕ} (E : w.ArtinGaloisNs1830 k) {R Q : ℕ} {z : w.W.M.F} {l B' : ℝ} (schemes_curves_mem_lem_272 : 1 ≤ k)
    (h_step_hyp_9322 : 1 ≤ Q) (h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) = k * R) (hH : E.H = k) (hDz : ∀ v, w.height_2 (E.z v) = w.height_2 z)
    (h_step_hyp_12788 : w.height_2 z ≤ l * B') (h_le_hyp_490 : 0 ≤ l * B') (hc0 : 0 ≤ w.artinGaloisDef_1328) :
    w.logSumDef w.artinGaloisDef_1328 E (Q + k) ≤ w.artinGaloisDef_1328 / 1000 * (2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
      (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) := by
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast schemes_curves_mem_lem_272
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast h_step_hyp_9322
  have h_step_hyp_14068 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h_log_le_hyp_1096 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg h_le_hyp_14672
  have h_log_le_hyp_76 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  unfold ConvexMeasureReductionNs.logSumDef
  rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, h_eq_hyp_1778, hH]
  have hK1 : (1 : ℝ) ≤ (k : ℝ) * R + 1 := by nlinarith
  have h_le_hyp_2840 : (2 : ℝ) ≤ 2 * (k : ℝ) * ((k : ℝ) * R + 1) := by nlinarith
  have h_log_eq_hyp_6 : Real.log 2 ≤ Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) := Real.log_le_log (by norm_num) h_le_hyp_2840
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) := le_trans (Real.log_nonneg (by norm_num)) h_log_eq_hyp_6
  have h_coeff_mem_hyp_6 : Real.log ((Q + k : ℕ) : ℝ) ≤ Real.log 2 + Real.log Q + Real.log k := by
    rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith
  have h_mem_hyp_3578 : 0 ≤ Real.log ((Q + k : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
  have matrixLinearDef_1242 : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    have h1 : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤ ((k : ℝ) * R + 1) ^ 2 * Real.log ((Q + k : ℕ) : ℝ) := by
      have : (k : ℝ) * R + 1 ≤ ((k : ℝ) * R + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this h_mem_hyp_3578
    have h2 : ((k : ℝ) * R + 1) ^ 2 * Real.log ((Q + k : ℕ) : ℝ) ≤
        ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h_zmod_hyp_30 : (k : ℝ) * w.height_2 z ≤ k * (l * B') := mul_le_mul_of_nonneg_left h_step_hyp_12788 (by positivity)
  have h_le_hyp_11684 : 0 ≤ (k : ℝ) * (l * B') := mul_nonneg (by positivity) h_le_hyp_490
  have h_mem_hyp_2608 : 0 ≤ ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    positivity
  have core_arithmetic_prop_lem_2620 : (k : ℝ) * w.height_2 z + ((k : ℝ) * R + 1) ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) +
      ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) := by
    have h3 : ((k : ℝ) * R + 1) ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) ≤
        ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hK2 : 0 ≤ w.artinGaloisDef_1328 * ((k : ℝ) * R + 1) ^ 2 := by positivity
  calc w.artinGaloisDef_1328 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * w.height_2 z + ((k : ℝ) * R + 1) ^ 2 *
        Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ))
      ≤ w.artinGaloisDef_1328 * ((k : ℝ) * R + 1) ^ 2 * (2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) :=
        mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 hK2
    _ = _ := by ring

end ArtinGaloisNs2396
end AnalyticZeroFree.Field.Quantitative
