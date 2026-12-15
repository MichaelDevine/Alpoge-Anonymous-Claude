module
public import Proofs.CoreArithmetic.FieldCoreArithmetic198
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure428Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2
public import Proofs.CoreArithmetic.FieldConvexMeasureLe
public import Proofs.MatrixLinear.FieldMatrixLinearFinite
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart25
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart78
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart56
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1972Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace TensorLiouvilleNs6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓)

theorem integrable_eq_lem_138 (c : CoreArithmeticNs2430 M) (s : O) (E : ℝ) :
    MeasureTheory.Integrable fun a => B.IsConvexMeasureLePred90 (c.step a) s E := by
  have h := ConvexMeasureNs2026.ConvexMeasureNs168.integrable_supp_integral_eq_lem c (fun 𝔟 => B.IsConvexMeasureLePred90 𝔟 s E) (B.convex_measure_eq_zero_lem_34 s E)
    (B.convex_measure_eq_zero_lem_770 s E)
  simpa using h

theorem integral_le_lem_50 (c : CoreArithmeticNs2430 M) {s u : O} (artin_galois_eq_lem_9628 : s ≠ u) (hP : s - u ∈ 𝔓) {z : M.F} {R : ℕ}
    (hz : ConvexMeasureNs836 z R) :
    c.matrixDef_630 (toF (coreArithmeticDef_198 u)) z R - z.integrable_integral_eq_of_tendsto_lem * (c.convex_measure_eq_lem_120 (algebraMap O 𝔽 s, 1)).integrable_integral_eq_of_tendsto_lem -
        ∫ a, B.IsConvexMeasureLePred90 (c.step a) s (2 * R) ≤
      B.norm_iff_lem.b (c.convex_measure_eq_lem_120 (algebraMap O 𝔽 s, 1)) (B.norm_iff_lem.nu_2 z) := by
  classical
  set p : 𝔽 × 𝔽 := (algebraMap O 𝔽 s, 1) with h_step_hyp_13888
  have hp : p ≠ 0 := by simp [h_step_hyp_13888, Prod.ext_iff]
  have h_step_hyp_39262 : s - u ≠ 0 := sub_ne_zero.2 artin_galois_eq_lem_9628
  have hw1 : 1 ≤ B.val (s - u) := (B.matrix_linear_prop_lem_254 (s - u) h_step_hyp_39262 1).1 (by simpa using hP)
  set artinGaloisDef_94 : ℝ≥0 := (B.val (s - u) : ℝ≥0) with matrix_linear_lt_lem_254
  set w : ℝ := (B.val (s - u) : ℝ) with hw
  have h_lt_hyp_888 : 0 < w := by rw [hw]; exact_mod_cast hw1
  have hqr : ((artinGaloisDef_94 : ℝ≥0) : ℝ) = w := by simp [matrix_linear_lt_lem_254, hw]
  have hm : mass_2 (M.Sub Unit) = 1 := B.convex_measure_eq_lem_1214
  set y := c.convex_measure_eq_lem_120 p with hy
  have core_arithmetic_exists_lem_630 : ∀ a, y.step a = (c.step a).convex_measure_eq_lem_120 p := fun a => ConvexMeasureRingNs.convex_measure_eq_lem_1106 _ a
  have h_eq_hyp_1468 : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : MatrixLinearNs1896 M => 𝔟.convex_measure_eq_lem_120 p) '' Set.range c.step := by
      rintro _ ⟨a, rfl⟩
      exact ⟨c.step a, ⟨a, rfl⟩, (core_arithmetic_exists_lem_630 a).symm⟩
    exact (c.fin.image _).subset hsub
  set n0 := B.norm_iff_lem.nu_2 (artinGaloisDef_94 • z) with core_arithmetic_le_lem_1142
  have h_eq_zero_hyp_154 : B.norm_iff_lem.convex_measure_eq_lem_7024 n0 = 0 := (B.norm_iff_lem.abs_eq_zero_lem_218 (artinGaloisDef_94 • z) 0).2.1
  have hg : (toF (coreArithmeticDef_198 u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [coreArithmeticDef_198, Matrix.det_fin_two]
  set f : MatrixLinearNs1896 M → ℝ := fun 𝔟 =>
    𝔟.matrixDef_630 (toF (coreArithmeticDef_198 u)) z R - z.integrable_integral_eq_of_tendsto_lem * 𝔟.artinGaloisDef_56 - B.IsConvexMeasureLePred90 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a =>
      (c.step a).matrixDef_630 (toF (coreArithmeticDef_198 u)) z R - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0 :=
    ConvexMeasureNs2026.ConvexMeasureNs168.integrable_supp_integral_eq_lem c (fun 𝔟 => 𝔟.matrixDef_630 (toF (coreArithmeticDef_198 u)) z R)
      (by simp only [ConvexMeasureNs2026.ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hz, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578])
      (by simp only [ConvexMeasureNs2026.ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hz, FilteredRingGrading.convex_measure_eq_lem_2104])
  have hI2 := FilteredRingGrading.integrable_integral_lt_lem y
  have has_deriv_eq_lem_70 := B.integrable_eq_lem_138 c s (2 * R)
  have hfeq : (fun a => f (c.step a)) = fun a =>
      ((c.step a).matrixDef_630 (toF (coreArithmeticDef_198 u)) z R - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0) -
        z.integrable_integral_eq_of_tendsto_lem * (ConvexMeasureNs2062.val (y.step a) - if a < 0 then mass_2 (M.Sub Unit) else 0) -
          B.IsConvexMeasureLePred90 (c.step a) s (2 * R) := by
    funext a
    rw [core_arithmetic_exists_lem_630 a, ConvexMeasureNs826.convex_measure_eq_lem_1920, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, hm]
    simp only [hf]
    split_ifs <;> ring
  have matrix_eq_zero_lem_168 : MeasureTheory.Integrable fun a =>
      ((c.step a).matrixDef_630 (toF (coreArithmeticDef_198 u)) z R - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0) -
        z.integrable_integral_eq_of_tendsto_lem * (ConvexMeasureNs2062.val (y.step a) - if a < 0 then mass_2 (M.Sub Unit) else 0) :=
    hI1.sub (hI2.const_mul _)
  have h_integral_hyp_20 : ∫ a, f (c.step a) =
      c.matrixDef_630 (toF (coreArithmeticDef_198 u)) z R - z.integrable_integral_eq_of_tendsto_lem * y.integrable_integral_eq_of_tendsto_lem - ∫ a, B.IsConvexMeasureLePred90 (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub matrix_eq_zero_lem_168 has_deriv_eq_lem_70,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← FilteredRingGrading.integral_le_lem_112]
    rfl
  have hfint : MeasureTheory.Integrable fun a => f (c.step a) := by
    rw [hfeq]
    exact matrix_eq_zero_lem_168.sub has_deriv_eq_lem_70
  have hgint : MeasureTheory.Integrable fun a => B.norm_iff_lem.T.convexMeasureDef_562 (B.norm_iff_lem.IsPolynomialRingsExistsPred102 ((c.step a).convex_measure_eq_lem_120 p)) n0.pt.1 := by
    have h' := ConvexMeasureNs2026.ConvexMeasureNs168.integrable_supp_integral_eq_lem (r := 0) c (fun 𝔟 => B.norm_iff_lem.T.convexMeasureDef_562 (B.norm_iff_lem.IsPolynomialRingsExistsPred102 (𝔟.convex_measure_eq_lem_120 p)) n0.pt.1)
      (by
        simp only [MatrixLinearNs1896.convex_measure_eq_lem_1444]
        rw [B.norm_iff_lem.matrix_eq_lem_1346]
        exact Closed2.card_abs_eq_zero_lem_12 n0.pt.2)
      (by
        simp only [MatrixLinearNs1896.convex_measure_eq_lem_1444]
        rw [B.norm_iff_lem.core_arithmetic_eq_lem_14748, Closed2.ConvexMeasureNs744.convex_measure_eq_lem_3062 n0.pt.2]
        exact h_eq_zero_hyp_154)
    simp only [ite_self, sub_zero] at h'
    exact h'
  have matrix_linear_exists_lem_288 : ∀ a, w * f (c.step a) ≤ B.norm_iff_lem.T.convexMeasureDef_562 (B.norm_iff_lem.IsPolynomialRingsExistsPred102 ((c.step a).convex_measure_eq_lem_120 p)) n0.pt.1 :=
    fun a => B.padic_val_le_lem_30 (c.deg a) artin_galois_eq_lem_9628 hP hz
  have hmono : ∫ a, w * f (c.step a) ≤ ∫ a, B.norm_iff_lem.T.convexMeasureDef_562 (B.norm_iff_lem.IsPolynomialRingsExistsPred102 ((c.step a).convex_measure_eq_lem_120 p)) n0.pt.1 :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint matrix_linear_exists_lem_288
  rw [MeasureTheory.integral_const_mul, h_integral_hyp_20] at hmono
  have hby : B.norm_iff_lem.b y n0 = ∫ a, B.norm_iff_lem.T.convexMeasureDef_562 (B.norm_iff_lem.IsPolynomialRingsExistsPred102 ((c.step a).convex_measure_eq_lem_120 p)) n0.pt.1 := by
    rw [B.norm_iff_lem.integral_eq_lem_404 y h_eq_hyp_1468 n0 h_eq_zero_hyp_154]
    simp_rw [core_arithmetic_exists_lem_630]
  rw [← hby] at hmono
  have h_step_hyp_28482 : ∀ n, B.norm_iff_lem.b y n = B.norm_iff_lem.b y.matrix_linear_eq_lem_3254 n := fun n => by
    have h' := B.norm_iff_lem.convex_measure_eq_lem_1024 1 (-y.integrable_integral_eq_of_tendsto_lem) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have h_eq_hyp_2426 : ∀ (x : M.F) (t : ℝ≥0), B.norm_iff_lem.nu_2 (t • x) = B.norm_iff_lem.nu_2 (t • x.matrix_linear_eq_lem_3254) := by
    intro x t
    show B.norm_iff_lem.val_fld_6074 (t • x).matrix_linear_eq_lem_3254 = B.norm_iff_lem.val_fld_6074 (t • x.matrix_linear_eq_lem_3254).matrix_linear_eq_lem_3254
    rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.convex_measure_eq_zero_lem_670 hm]
  have hy0 : y.matrix_linear_eq_lem_3254.integrable_integral_eq_of_tendsto_lem = 0 := FilteredRingGrading.convex_measure_eq_zero_lem_532 hm y
  have hx0 : (artinGaloisDef_94 • z.matrix_linear_eq_lem_3254).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm, mul_zero]
  have polynomial_rings_eq_lem_774 : (1 : ℝ≥0) ≤ artinGaloisDef_94 := by rw [matrix_linear_lt_lem_254]; exact_mod_cast hw1
  have h_lt_hyp_1826 : artinGaloisDef_94⁻¹ ≤ 1 := inv_le_one_of_one_le₀ polynomial_rings_eq_lem_774
  have mvpoly_poly_supp_mem_lem_114 := core_arithmetic_le_lem_1952 B.norm_iff_lem hy0 hx0 h_lt_hyp_1826
  have polynomial_rings_eq_lem_1442 : artinGaloisDef_94 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos polynomial_rings_eq_lem_774)
  have h_step_hyp_62604 : artinGaloisDef_94⁻¹ • artinGaloisDef_94 • z.matrix_linear_eq_lem_3254 = z.matrix_linear_eq_lem_3254 := by rw [smul_smul, inv_mul_cancel₀ polynomial_rings_eq_lem_1442, one_smul]
  rw [h_step_hyp_62604] at mvpoly_poly_supp_mem_lem_114
  have e1 : B.norm_iff_lem.b y n0 = B.norm_iff_lem.b y.matrix_linear_eq_lem_3254 (B.norm_iff_lem.nu_2 (artinGaloisDef_94 • z.matrix_linear_eq_lem_3254)) := by
    rw [h_step_hyp_28482, core_arithmetic_le_lem_1142, h_eq_hyp_2426]
  have e2 : B.norm_iff_lem.b y (B.norm_iff_lem.nu_2 z) = B.norm_iff_lem.b y.matrix_linear_eq_lem_3254 (B.norm_iff_lem.nu_2 z.matrix_linear_eq_lem_3254) := by
    rw [h_step_hyp_28482]
    have h' := h_eq_hyp_2426 z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have h_eq_hyp_2358 : ((artinGaloisDef_94⁻¹ : ℝ≥0) : ℝ) = 1 / w := by rw [NNReal.coe_inv, hqr, one_div]
  rw [h_eq_hyp_2358, ← e1] at mvpoly_poly_supp_mem_lem_114
  calc _ = 1 / w * (w * (c.matrixDef_630 (toF (coreArithmeticDef_198 u)) z R - z.integrable_integral_eq_of_tendsto_lem * y.integrable_integral_eq_of_tendsto_lem -
          ∫ a, B.IsConvexMeasureLePred90 (c.step a) s (2 * R))) := by field_simp
    _ ≤ 1 / w * B.norm_iff_lem.b y n0 := by gcongr
    _ ≤ _ := mvpoly_poly_supp_mem_lem_114

end TensorLiouvilleNs6
end AnalyticZeroFree.Field
