module
public import Proofs.CoreArithmetic.FieldMatrixDetLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart62
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart11
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4
import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

theorem ConvexMeasureNs1422.core_arithmetic_le_lem_948 {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {N : ConvexMeasureNs826.{0} K} (ξ : ConvexMeasureNs1422 Λ N)
    (x : OnePoint K) (Φ : N.F) {a₀ : ℝ≥0} (ha : 0 < a₀) :
    dist (ξ.convex_measure_eq_lem_120 x) Φ ^ 2 ≤ norm_integral_eq_of_measurable_lem Φ ^ 2 + norm_integral_eq_of_measurable_lem ξ ^ 2 - 2 * ConvexMeasureNs1422.convex_measure_le_lem_46 x (a₀ • Φ) ξ / a₀ := by
  have h1 := ConvexMeasureNs1422.convex_measure_le_lem_3826 (ξ := ξ) (s := x) (z := a₀ • Φ)
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_1146] at h1
  have ha' : (0 : ℝ) < a₀ := ha
  have h2 : ConvexMeasureNs1422.convex_measure_le_lem_46 x (a₀ • Φ) ξ / a₀ ≤ tensorLiouvilleDef_126 Φ (ξ.convex_measure_eq_lem_120 x) := by
    rw [div_le_iff₀ ha']; linarith
  rw [CoreArithmeticNs3666.abs_le_lem_16, ConvexMeasureNs1422.convex_measure_eq_lem_4080, CoreArithmeticNs3666.convex_measure_eq_lem_500 (ξ.convex_measure_eq_lem_120 x) Φ, mul_div_assoc]
  linarith

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem core_arithmetic_prop_of_matrix_det_lem {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) (a₀ : ℝ≥0)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (PrimeZmodPrimeStruct P)} (hgx : g.map ι = matrixDef_26 x)
    (hoff : D.MatrixLinearNs2764 (matrixMatrixDef_62 (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ} (hOr : Z.CoreArithmeticNs28 D.matrixLinearDef_38 x q ≤ Or)
    {Φ : R.F} {e₁ : ℝ} (he : dist (Z.primeDef_126 ((k : ℝ≥0)⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g)))) (a₀ • Φ) ≤ e₁)
    {t : ℝ≥0} (ht : t ≤ a₀) :
    t * (norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g))) ^ 2 / k - Or - e₁ * norm_integral_eq_of_measurable_lem (Z.coreArithmeticDef_1930 D.matrixLinearDef_38)) / ((k : ℝ) * a₀ ^ 2) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 x (t • Φ) (Z.IsConvexMeasureEqZeroPred14 D.matrixLinearDef_38 k a₀) := by
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have core_arithmetic_exists_lem_758 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h_le_hyp_14672 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have diff_det_eq_of_matrix_lem_6 : (toF g : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    rw [show (toF g : Matrix (Fin 2) (Fin 2) 𝔽) = (algebraMap O 𝔽).mapMatrix g from rfl, ← RingHom.map_det, hg,
      map_one]
    exact one_ne_zero
  have hct := convex_measure_le_lem_840 D hk diff_det_eq_of_matrix_lem_6 hoff (k : ℝ≥0) (by push_cast; linarith) core_arithmetic_exists_lem_758 D.matrixLinearDef_38
  rw [CoreArithmeticNs2430.matrix_linear_le_lem_1108 (c := D.matrixLinearDef_38) hoff.1, NNReal.coe_natCast] at hct
  have hI := D.convex_measure_eq_lem_882 hoff.1
  have h_eq_hyp_1778 : (D.PolynomialRingsNs1248 : ℝ) ≤ k * R₀ := by
    have : D.PolynomialRingsNs1248 ≤ k * R₀ := by
      unfold ConvexMeasureNs2026.Data2.PolynomialRingsNs1248
      calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
        _ = k * R₀ := by simp
    exact_mod_cast this
  have hinv : ((k : ℝ≥0)⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero core_arithmetic_exists_lem_758
  have hlo : ((k : ℝ≥0)⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g))).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 hinv]
    apply top_unique
    rw [← hI.2.1]
    apply (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g))).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 hinv]
    apply bot_unique
    rw [← hI.2.2]
    apply (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    have : (1 : ℝ) ≤ k := by exact_mod_cast schemes_curves_mem_lem_272
    nlinarith
  have h_step_hyp_26672 := Z.matrix_linear_le_of_matrix_det_lem_2 D.matrixLinearDef_38 hg hgx hlo hhi (q := q) (by omega)
  have hlip := ConvexMeasureNs1422.matrix_linear_le_lem_2242 (ξ := Z.coreArithmeticDef_1930 D.matrixLinearDef_38) (s := x)
    (z := Z.primeDef_126 ((k : ℝ≥0)⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g)))) (z' := a₀ • Φ)
  have hn := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (Z.coreArithmeticDef_1930 D.matrixLinearDef_38)
  have h5 := mul_le_mul_of_nonneg_right he hn
  have hA : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g))) ^ 2 / k - Or - e₁ * norm_integral_eq_of_measurable_lem (Z.coreArithmeticDef_1930 D.matrixLinearDef_38) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 x (a₀ • Φ) (Z.coreArithmeticDef_1930 D.matrixLinearDef_38) := by linarith
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ a₀ by simp) with ha | ha
  · have matrix_linear_exists_lem_1318 : t = 0 := le_antisymm (by rw [ha]; exact ht) (by simp)
    subst matrix_linear_exists_lem_1318
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968]
    simp
  · have ha' : (0 : ℝ) < a₀ := ha
    set s : ℝ≥0 := t / a₀ with hs
    have hs1 : s ≤ 1 := div_le_one_of_le₀ ht (by simp)
    have h_eq_hyp_6910 : CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (0 : R.F) (a₀ • Φ) (s : ℝ) = t • Φ := by
      rw [CoreArithmeticNs3666.CoreArithmeticNs2318.core_arithmetic_eq_lem_25250 _ hs1, smul_smul, hs, div_mul_cancel₀ t ha.ne']
    have h_eq_hyp_8450 := ConvexMeasureNs1422.matrix_linear_eq_lem_7412 (ξ := Z.IsConvexMeasureEqZeroPred14 D.matrixLinearDef_38 k a₀) (s := x) 0 (a₀ • Φ) (s : ℝ)
      ⟨s.2, by exact_mod_cast hs1⟩
    simp only at h_eq_hyp_8450
    rw [h_eq_hyp_6910, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, mul_zero, zero_add, Z.core_arithmetic_eq_lem_19412] at h_eq_hyp_8450
    have h_lt_hyp_96 : (s : ℝ) = t / a₀ := by rw [hs, NNReal.coe_div]
    rw [h_lt_hyp_96] at h_eq_hyp_8450
    have hka : (0 : ℝ) < k * a₀ := mul_pos h_le_hyp_14672 ha'
    calc (t : ℝ) * (norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g))) ^ 2 / k - Or - e₁ * norm_integral_eq_of_measurable_lem (Z.coreArithmeticDef_1930 D.matrixLinearDef_38)) / (k * a₀ ^ 2)
        = (t / a₀) * ((norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g))) ^ 2 / k - Or - e₁ * norm_integral_eq_of_measurable_lem (Z.coreArithmeticDef_1930 D.matrixLinearDef_38)) /
            (k * a₀)) := by field_simp
      _ ≤ (t / a₀) * (ConvexMeasureNs1422.convex_measure_le_lem_46 x (a₀ • Φ) (Z.coreArithmeticDef_1930 D.matrixLinearDef_38) / (k * a₀)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA hka.le) (by positivity)
      _ ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 x (t • Φ) (Z.IsConvexMeasureEqZeroPred14 D.matrixLinearDef_38 k a₀) := h_eq_hyp_8450

theorem core_arithmetic_prop_of_matrix_det_lem_2 {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {a₀ : ℝ≥0} (ha : 0 < a₀) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (PrimeZmodPrimeStruct P)}
    (hgx : g.map ι = matrixDef_26 x) (hoff : D.MatrixLinearNs2764 (matrixMatrixDef_62 (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ}
    (hOr : Z.CoreArithmeticNs28 D.matrixLinearDef_38 x q ≤ Or) {Φ : R.F} {e₁ : ℝ}
    (he : dist (Z.primeDef_126 ((k : ℝ≥0)⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g)))) (a₀ • Φ) ≤ e₁) :
    dist ((Z.IsConvexMeasureEqZeroPred14 D.matrixLinearDef_38 k a₀).convex_measure_eq_lem_120 x) Φ ^ 2 ≤ norm_integral_eq_of_measurable_lem Φ ^ 2 + norm_integral_eq_of_measurable_lem (Z.IsConvexMeasureEqZeroPred14 D.matrixLinearDef_38 k a₀) ^ 2 -
      2 * ((norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g))) ^ 2 / k - Or - e₁ * norm_integral_eq_of_measurable_lem (Z.coreArithmeticDef_1930 D.matrixLinearDef_38)) / ((k : ℝ) * a₀ ^ 2)) := by
  have h := Z.core_arithmetic_prop_of_matrix_det_lem D hk hR a₀ hg hgx hoff hq hOr he (le_refl a₀)
  have h2 := ConvexMeasureNs1422.core_arithmetic_le_lem_948 (Z.IsConvexMeasureEqZeroPred14 D.matrixLinearDef_38 k a₀) x Φ ha
  have ha' : (0 : ℝ) < a₀ := ha
  have h3 : (norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g))) ^ 2 / k - Or - e₁ * norm_integral_eq_of_measurable_lem (Z.coreArithmeticDef_1930 D.matrixLinearDef_38)) / ((k : ℝ) * a₀ ^ 2) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 x (a₀ • Φ) (Z.IsConvexMeasureEqZeroPred14 D.matrixLinearDef_38 k a₀) / a₀ := by
    rw [le_div_iff₀ ha']
    calc _ = (a₀ : ℝ) * (norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g))) ^ 2 / k - Or - e₁ * norm_integral_eq_of_measurable_lem (Z.coreArithmeticDef_1930 D.matrixLinearDef_38)) /
          ((k : ℝ) * a₀ ^ 2) := by ring
      _ ≤ _ := h
  rw [mul_div_assoc] at h2
  linarith

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
