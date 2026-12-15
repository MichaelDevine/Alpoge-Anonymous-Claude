module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart52
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart15
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart34
import Proofs.ConvexMeasure.ConvexMeasureNs830ConvexMeasureNs98Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart27
import Proofs.MatrixLinear.ConvexMeasureNs1874ActionConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34 ConvexMeasureNs1730 ConvexMeasureNs1874 ConvexMeasureNs830
variable [IsAlgClosed K]
theorem convex_measure_exists_lem_192 (hM : M.mass_2 = 1) {ι : Type} [Fintype ι] (𝒢 : ι → ConvexMeasureNs34 a)
    (h : ∀ i k, ConvexMeasureNs92 (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : TensorLiouvilleUltraNs (𝒢 i₀) ε) (Ψ : TensorLiouvilleUltraNs (𝒢 i₀).det_sum_exists_lem ε), Φ.CoreArithmeticNs50 ε ∧ (∀ i, Φ.ConvexMeasureNs1696 (𝒢 i) ε) ∧
      tensorLiouvilleDef_126 Ψ.sig Ψ.matrixLinearDef_486 - ε ≤ tensorLiouvilleDef_126 Φ.sig (a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.matrixLinearDef_486) := by
  set X := 𝒢 i₀
  have hc : ∀ i, ConvexMeasureNs92 X (𝒢 i) := h i₀
  have hβ : FilteredRingGrading.ConvexMeasureShiftNs (X.h 1) (X.f 1) := (core_arithmetic_eq_lem_16966 X 1).symm
  obtain ⟨η, hη, abs_ne_zero_lem_284⟩ := convex_measure_exists_lem_444 hM hc h hε Finset.univ hε
  obtain ⟨j₁, h_step_hyp_53804, integrable_eq_fld_4⟩ := convex_measure_eq_lem_4922 hM X hη
  obtain ⟨j₂, h_le_hyp_1872, integrable_eq_fld_2⟩ := convex_measure_eq_lem_4922 hM X.det_sum_exists_lem hε
  obtain ⟨B, hB, h_step_hyp_18248⟩ : ∃ B > 0, norm_integral_eq_of_measurable_lem X.det_sum_exists_lem.convexMeasureDef_654 + ε + (p + 1) / 2 * norm_integral_eq_of_measurable_lem (X.det_sum_exists_lem.f 0) ≤ B :=
    ⟨max 1 _, lt_max_of_lt_left one_pos, le_max_right _ _⟩
  obtain ⟨ϱ, h_lt_hyp_82, j, hj, j', hj', θ', h_step_hyp_27092, sum_ne_zero_of_abs_lem⟩ := convex_measure_exists_lem_310 hM (zmodZmodDef_272 p K) (zmodZmodDef_100 p X.convex_measure_eq_lem_6218) (convex_measure_eq_lem_4388 X)
    hβ (convex_measure_mem_lem_248 fun s => by rw [sum_mem_of_zmod_lem_28]; exact (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_852 s).1)
    (div_pos hε hB) (max j₁ j₂) (max h_step_hyp_53804 h_le_hyp_1872)
  obtain ⟨Φ₀, h_step_hyp_60184, h_step_hyp_53390, -, h_step_hyp_9066⟩ := integrable_eq_fld_4 j' (le_of_max_le_left hj') ϱ (le_of_max_le_left h_lt_hyp_82) 0
    ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, hΨ, h_step_hyp_52962, -⟩ := integrable_eq_fld_2 j (le_of_max_le_right hj) ϱ (le_of_max_le_right h_lt_hyp_82) θ' h_step_hyp_27092
  obtain ⟨Φ, D, cut, small⟩ := abs_ne_zero_lem_284 Φ₀
  refine ⟨Φ, Ψ, convex_measure_le_lem_1122 (cut.schemes_curves_eq_lem_248 0 h_step_hyp_9066) hε.le, fun i n hn => ?_, ?_⟩
  · interval_cases n
    · exact small i (Finset.mem_univ i)
    · linarith [convex_measure_le_lem_3622 (𝒢 i) Φ.H₀, small i (Finset.mem_univ i),
        cut.abelian_heights_le_lem_270 fun k => convex_measure_le_lem_1322 (h i k), convex_measure_le_lem_2810 h_step_hyp_53390 (hc i)]
    · linarith [cut.abelian_heights_le_lem_270 fun k => abs_eq_lem_776 (h i k) 2, convex_measure_le_lem_2476 h_step_hyp_53390 (hc i)]
  have hd : dist ((convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j' 0 ϱ).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.sig)) Φ₀.sig ≤ ε / B := by
    rw [dist_comm, TensorLiouvilleUltraNs.sig, TensorLiouvilleUltraNs.H₀, h_step_hyp_60184, convex_measure_eq_lem_6286 hM X, TensorLiouvilleUltraNs.sig, TensorLiouvilleUltraNs.H₀, hΨ, convex_measure_eq_lem_2188 hM X hβ]
    exact sum_ne_zero_of_abs_lem
  set c := convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j' 0 ϱ
  set u := a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.matrixLinearDef_486
  set w := a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.sig
  have hn : norm_integral_eq_of_measurable_lem u * (ε / B) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hB, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by linarith [convex_measure_eq_lem_5768 a (primeDef_232 p 0 1) Ψ.matrixLinearDef_486, convex_measure_le_lem_3514 Ψ]) hε.le
  rw [← convex_measure_eq_lem_7042 a (primeDef_232 p 0 1), cut.sig hc (convex_measure_le_lem_2810 h_step_hyp_53390 X.matrix_linear_eq_lem_12230)]
  linarith [convex_measure_le_lem_3478 c (convex_measure_eq_lem_3668 X.matrix_linear_eq_lem_3368 j' 0 ϱ (convex_measure_prop_lem_1514 h_step_hyp_52962 (hc i₀))) w, convex_measure_eq_lem_500 u Φ₀.sig,
    convex_measure_le_lem_66 u (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 w) Φ₀.sig, convex_measure_eq_lem_500 u (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 w), mul_le_mul_of_nonneg_left hd
    (convex_measure_eq_zero_lem_728 u), cut.convex_measure_iff_lem_230 (fun i => convex_measure_prop_lem_1514 h_step_hyp_52962 (hc i)) Φ₀.sig]

theorem convex_measure_exists_lem_348 (hM : M.mass_2 = 1) (d : ConvexMeasureNs552 a b) {X : ConvexMeasureNs34 a} {X' : ConvexMeasureNs34 b}
    (hX : d.CoreArithmeticNs3616 X X') (z : N.F) (hz : FilteredRingGrading.WittSubspacePointsNs4 X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : TensorLiouvilleUltraNs X ε) (Ψ : TensorLiouvilleUltraNs X.det_sum_exists_lem ε), (∀ Z, Φ.MatrixLinearProductsNs ε Z) ∧ (∀ Y, Φ.ConvexMeasureNs106 ε Y) ∧ (∀ Z, Ψ.MatrixLinearProductsNs ε Z) ∧
      (∀ Y, Ψ.ConvexMeasureNs106 ε Y) ∧ tensorLiouvilleDef_126 (d.convexMeasureDef_370 (a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.sig)) z - ε ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.sig) z := by
  obtain ⟨h₁, h₂⟩ := convex_measure_eq_lem_5902 hX
  have ho := X'.matrix_linear_ne_zero_lem_712
  rw [← h₁, ← h₂] at hz ho
  obtain ⟨h_step_hyp_9558, off⟩ := convex_measure_exists_lem_220 hM (convex_measure_eq_lem_4388 X) (core_arithmetic_eq_lem_16966 X 1).symm _ (convex_measure_le_lem_742 X) (0 : K)
    d.toConvexMeasureNs2184 ho z hz hε
  obtain ⟨j₁, h_step_hyp_53804, integrable_eq_fld_4⟩ := convex_measure_eq_lem_4922 hM X hε
  obtain ⟨j₂, h_le_hyp_1872, integrable_eq_fld_2⟩ := convex_measure_eq_lem_4922 hM X.det_sum_exists_lem hε
  obtain ⟨θ, hθ, θ', h_step_hyp_27092, hle⟩ := off (max h_step_hyp_9558 (max h_step_hyp_53804 h_le_hyp_1872)) (le_max_left ..) (max j₁ j₂)
  obtain ⟨Φ, hΦ, pos, var, -⟩ := integrable_eq_fld_4 _ (le_max_left ..) _ (le_max_of_le_right (le_max_left ..)) θ
    hθ
  obtain ⟨Ψ, hΨ, h_step_hyp_52962, h_step_hyp_37846, -⟩ := integrable_eq_fld_2 _ (le_max_right ..) _ (le_max_of_le_right (le_max_right ..))
    θ' h_step_hyp_27092
  refine ⟨Φ, Ψ, fun Z => convex_measure_le_lem_40 (pos Z) hε.le, var, fun Z => convex_measure_le_lem_40 (h_step_hyp_52962 Z) hε.le, h_step_hyp_37846, ?_⟩
  rw [TensorLiouvilleUltraNs.sig, TensorLiouvilleUltraNs.sig, TensorLiouvilleUltraNs.H₀, TensorLiouvilleUltraNs.H₀, hΦ, hΨ, convex_measure_eq_lem_6286 hM X, convex_measure_eq_lem_2188 hM X (core_arithmetic_eq_lem_16966 X 1).symm]
  exact hle

end PlacedTensorLiouville.MatrixLinearNs370
