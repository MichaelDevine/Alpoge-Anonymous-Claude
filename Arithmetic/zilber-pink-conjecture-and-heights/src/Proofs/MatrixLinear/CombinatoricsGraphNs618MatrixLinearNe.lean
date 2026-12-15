module
public import Proofs.ConvexMeasure.FieldConvexMeasure480
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart9
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleData2
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart18
import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart62
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart11

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

theorem matrix_linear_ne_zero_of_matrix_det_lem_10 {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    matrixMatrixDef_62 g ≠ 0 := by
  intro h0
  simp only [matrixMatrixDef_62, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h0
  exact hg (by rw [Matrix.det_fin_two, h0.1, h0.2]; ring)

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem matrix_linear_le_of_matrix_det_lem_10 {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (PrimeZmodPrimeStruct P)} (hgx : g.map ι = matrixDef_26 x)
    (hoff : D.MatrixLinearNs2764 (matrixMatrixDef_62 (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) :
    dist (Z.primeDef_126 ((k : ℝ≥0)⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF g)))) ((k : ℝ≥0)⁻¹ • Z.coreArithmeticDef_1612 D.matrixLinearDef_38 (matrixMatrixDef_62 (matrixDef_26 x))) ^ 2 ≤
      2 * Z.CoreArithmeticNs28 D.matrixLinearDef_38 x q / k := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have h_eq_hyp_4166 : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
    have h := (algebraMap O 𝔽).map_det g
    rw [hg, map_one] at h
    rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
    exact one_ne_zero
  have hd : (matrixDef_26 x).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  have hp0 : matrixMatrixDef_62 (toF (𝔽 := 𝔽) g) ≠ 0 := matrix_linear_ne_zero_of_matrix_det_lem_10 h_eq_hyp_4166
  have polynomial_rings_eq_lem_1442 : matrixMatrixDef_62 (matrixDef_26 x) ≠ 0 := matrix_linear_ne_zero_of_matrix_det_lem_10 hd
  set H := D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF (𝔽 := 𝔽) g)) with hH
  set F := Z.coreArithmeticDef_1612 D.matrixLinearDef_38 (matrixMatrixDef_62 (matrixDef_26 x)) with hF
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have core_arithmetic_exists_lem_758 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h_ne_zero_hyp_54 : (k : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero core_arithmetic_exists_lem_758
  have h1 := convex_measure_le_lem_840 D hk h_eq_hyp_4166 hoff (k : ℝ≥0) (by push_cast; linarith) core_arithmetic_exists_lem_758 D.matrixLinearDef_38
  have val_fld_5684 := D.convex_measure_eq_lem_882 hp0
  have h_eq_hyp_1778 : (D.PolynomialRingsNs1248 : ℝ) ≤ k * R₀ := by exact_mod_cast sum_le_lem_672 D hR
  have core_arithmetic_eq_lem_1694 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : ∀ a : ℝ, ((k : ℝ≥0)⁻¹ • H).step a = H.step (a * k) := by
    intro a
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 h_ne_zero_hyp_54]
    congr 1
    simp [div_eq_mul_inv]
  have hlo : ((k : ℝ≥0)⁻¹ • H).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [hs]
    refine top_le_iff.1 ?_
    rw [← val_fld_5684.2.1]
    apply H.anti
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • H).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [hs]
    refine le_bot_iff.1 ?_
    rw [← val_fld_5684.2.2]
    apply H.anti
    push_cast
    nlinarith
  have h2 := Z.convex_measure_le_of_matrix_det_lem_2 D.matrixLinearDef_38 hg hgx hlo hhi (q := q) (by omega)
  have h3 := CoreArithmeticNs2430.convex_measure_le_lem_3826 hd (Z.coreArithmeticDef_1148 D.matrixLinearDef_38) (Z.primeDef_126 ((k : ℝ≥0)⁻¹ • H))
  have h_eq_hyp_8116 : (Z.coreArithmeticDef_1148 D.matrixLinearDef_38).convex_measure_eq_lem_120 (matrixMatrixDef_62 (matrixDef_26 x)) = F := rfl
  rw [h_eq_hyp_8116] at h3
  have h_step_hyp_30434 : D.matrixLinearDef_38.convexMeasureDef_492 D.matrixLinearDef_38 = norm_integral_eq_of_measurable_lem H ^ 2 := CoreArithmeticNs2430.matrix_linear_le_lem_1108 D.matrixLinearDef_38 hp0
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem F ^ 2 = norm_integral_eq_of_measurable_lem H ^ 2 := by
    rw [FilteredRingGrading.integral_eq_lem_364, FilteredRingGrading.integral_eq_lem_364, hF, Z.core_arithmetic_eq_lem_11348 D.matrixLinearDef_38 polynomial_rings_eq_lem_1442 hp0]
  have hny : norm_integral_eq_of_measurable_lem (Z.primeDef_126 ((k : ℝ≥0)⁻¹ • H)) = norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • H) := (Z.convex_measure_eq_lem_1674 _).2
  rw [CoreArithmeticNs3666.abs_le_lem_16, hny, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064]
  rw [h_step_hyp_30434] at h1
  set y := Z.primeDef_126 ((k : ℝ≥0)⁻¹ • H)
  have h_cont_hyp_248 : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
  rw [h_cont_hyp_248]
  have h_eq_hyp_6302 : (((k : ℝ≥0) : ℝ≥0) : ℝ) = (k : ℝ) := by push_cast; rfl
  rw [h_eq_hyp_6302] at h1
  have hip : norm_integral_eq_of_measurable_lem H ^ 2 / k - Z.CoreArithmeticNs28 D.matrixLinearDef_38 x q ≤ tensorLiouvilleDef_126 y F := by linarith
  have h_le_hyp_916 : (k : ℝ)⁻¹ * k = 1 := inv_mul_cancel₀ h_lt_hyp_660.ne'
  have key : ((k : ℝ)⁻¹ * norm_integral_eq_of_measurable_lem H) ^ 2 + ((k : ℝ)⁻¹ * norm_integral_eq_of_measurable_lem F) ^ 2 - 2 * ((k : ℝ)⁻¹ * tensorLiouvilleDef_126 y F) =
      (k : ℝ)⁻¹ * (2 * (norm_integral_eq_of_measurable_lem H ^ 2 / k - tensorLiouvilleDef_126 y F)) := by
    rw [mul_pow, mul_pow, h_ne_zero_hyp_980]; field_simp; ring
  rw [key]
  have hki : 0 < (k : ℝ)⁻¹ := inv_pos.2 h_lt_hyp_660
  calc (k : ℝ)⁻¹ * (2 * (norm_integral_eq_of_measurable_lem H ^ 2 / k - tensorLiouvilleDef_126 y F)) ≤ (k : ℝ)⁻¹ * (2 * Z.CoreArithmeticNs28 D.matrixLinearDef_38 x q) := by
        apply mul_le_mul_of_nonneg_left _ hki.le; linarith
    _ = 2 * Z.CoreArithmeticNs28 D.matrixLinearDef_38 x q / k := by field_simp

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
