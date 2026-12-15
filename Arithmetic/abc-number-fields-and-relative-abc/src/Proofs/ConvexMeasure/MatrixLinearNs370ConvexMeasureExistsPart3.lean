module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart27
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart7
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart20
import Proofs.ConvexMeasure.ConvexMeasureNs830ConvexMeasureNs98
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs1874ActionConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34 ConvexMeasureNs1730 ConvexMeasureNs1874 ConvexMeasureNs830
variable [IsAlgClosed K]
theorem convex_measure_exists_lem_192 (hM : M.mass_2 = 1) {ι : Type} [Fintype ι] (𝒢 : ι → ConvexMeasureNs34 a)
    (h : ∀ i k, ConvexMeasureNs92 (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : TensorLiouvilleUltraNs (𝒢 i₀) ε) (Ψ : TensorLiouvilleUltraNs (𝒢 i₀).det_sum_exists_lem ε), Φ.CoreArithmeticNs50 ε ∧ (∀ i, Φ.ConvexMeasureNs1696 (𝒢 i) ε) ∧
      tensorLiouvilleDef_126 Ψ.sig Ψ.matrixLinearDef_486 - ε ≤ tensorLiouvilleDef_126 Φ.sig (a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.matrixLinearDef_486) := by
  set X := 𝒢 i₀
  have hc : ∀ i, ConvexMeasureNs92 X (𝒢 i) := h i₀
  obtain ⟨η, hη, abs_ne_zero_lem_284⟩ := convex_measure_exists_lem_444 hM hc h hε Finset.univ hε
  obtain ⟨j₁, h_step_hyp_53804, fibre⟩ := convex_measure_eq_lem_4922 hM X hη
  obtain ⟨j₂, h_le_hyp_1872, h_step_hyp_8008⟩ := convex_measure_eq_lem_4922 hM X.det_sum_exists_lem hε
  set B := norm_integral_eq_of_measurable_lem X.det_sum_exists_lem.convexMeasureDef_654 + ε + (p + 1) / 2 * norm_integral_eq_of_measurable_lem (X.det_sum_exists_lem.f 0)
  have hB : 0 < B := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (convex_measure_eq_zero_lem_728 _) hε)
    (mul_nonneg (by positivity) (convex_measure_eq_zero_lem_728 _))
  obtain ⟨ϱ, h_lt_hyp_82, j, hj, j', hj', θ', h_step_hyp_27092, sum_ne_zero_of_abs_lem⟩ := convex_measure_exists_lem_310 (p := p) hM (zmodZmodDef_272 p K) (zmodZmodDef_100 p X.convex_measure_eq_lem_6218) (convex_measure_eq_lem_4388 X)
    (core_arithmetic_eq_lem_16966 X 1).symm (convex_measure_mem_lem_248 fun s => by rw [sum_mem_of_zmod_lem_28]; exact (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_852 s).1)
    (div_pos hε hB) (max j₁ j₂) (max h_step_hyp_53804 h_le_hyp_1872)
  obtain ⟨Φ₀, H₀, pos, -, schemes_curves_eq_lem_248⟩ := fibre j' (le_of_max_le_left hj') ϱ (le_of_max_le_left h_lt_hyp_82) 0 ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, h_step_hyp_40564, pos', -, -⟩ := h_step_hyp_8008 j (le_of_max_le_right hj) ϱ (le_of_max_le_right h_lt_hyp_82) θ' h_step_hyp_27092
  rw [← convex_measure_eq_lem_6996, ← convex_measure_eq_lem_6286 hM, ← convex_measure_eq_lem_2188 hM, ← H₀, ← h_step_hyp_40564, ← TensorLiouvilleUltraNs.sig, ← TensorLiouvilleUltraNs.sig] at sum_ne_zero_of_abs_lem
  obtain ⟨Φ, D, cut, small⟩ := abs_ne_zero_lem_284 Φ₀
  refine ⟨Φ, Ψ, convex_measure_le_lem_1122 (cut.schemes_curves_eq_lem_248 0 schemes_curves_eq_lem_248) hε.le, fun i n hn => ?_, ?_⟩
  · have V := (cut.abelian_heights_le_lem_270 fun k => convex_measure_le_lem_1322 (h i k)).trans (convex_measure_le_lem_2810 pos (hc i))
    have two := (cut.abelian_heights_le_lem_270 fun k => abs_eq_lem_776 (h i k) 2).trans (convex_measure_le_lem_2476 pos (hc i))
    have zero := small i (Finset.mem_univ i)
    interval_cases n
    · exact zero
    · linarith [convex_measure_le_lem_3622 (𝒢 i) Φ.H₀]
    · exact two.trans hε.le
  · set u := a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.matrixLinearDef_486
    have abs_le_lem_984 : ∀ i, (𝒢 i).IsMatrixLinearEqPred1266 0 u := fun i => convex_measure_prop_lem_1514 pos' (hc i)
    have IsCardSumLePred6 := convex_measure_le_lem_3478 _ (convex_measure_eq_lem_3668 (p := p) X.matrix_linear_eq_lem_3368 j' 0 ϱ (abs_le_lem_984 i₀)) (a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.sig)
    have IsSumZmodLePred8 := convex_measure_le_lem_66 u ((convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j' 0 ϱ).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.sig)) Φ₀.sig
    have err : norm_integral_eq_of_measurable_lem u * dist ((convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j' 0 ϱ).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.sig)) Φ₀.sig ≤ ε := by
      rw [dist_comm, convex_measure_eq_lem_5768]
      exact (mul_le_mul (convex_measure_le_lem_3514 Ψ) sum_ne_zero_of_abs_lem dist_nonneg hB.le).trans_eq (mul_div_cancel₀ ε hB.ne')
    rw [convex_measure_eq_lem_500 u, convex_measure_eq_lem_500 u] at IsSumZmodLePred8
    rw [cut.sig hc (convex_measure_le_lem_2810 pos X.matrix_linear_eq_lem_12230), ← convex_measure_eq_lem_7042 a (primeDef_232 p 0 1)]
    linarith [cut.convex_measure_iff_lem_230 abs_le_lem_984 Φ₀.sig]
theorem convex_measure_exists_lem_348 (hM : M.mass_2 = 1) (d : ConvexMeasureNs552 a b) {X : ConvexMeasureNs34 a} {X' : ConvexMeasureNs34 b} (hX : d.CoreArithmeticNs3616 X X')
    (z : N.F) (hz : FilteredRingGrading.WittSubspacePointsNs4 X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : TensorLiouvilleUltraNs X ε) (Ψ : TensorLiouvilleUltraNs X.det_sum_exists_lem ε), (∀ Z, Φ.MatrixLinearProductsNs ε Z) ∧ (∀ Y, Φ.ConvexMeasureNs106 ε Y) ∧ (∀ Z, Ψ.MatrixLinearProductsNs ε Z) ∧
      (∀ Y, Ψ.ConvexMeasureNs106 ε Y) ∧ tensorLiouvilleDef_126 (d.convexMeasureDef_370 (a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.sig)) z - ε ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.sig) z := by
  obtain ⟨hV, hV'⟩ := convex_measure_eq_lem_5902 hX
  obtain ⟨h_step_hyp_9558, h_step_hyp_41538⟩ := convex_measure_exists_lem_220 hM (convex_measure_eq_lem_4388 X) (core_arithmetic_eq_lem_16966 X 1).symm (zmodDef_148 X.convex_measure_eq_lem_6218) (convex_measure_le_lem_742 X) (0 : K)
    d.toConvexMeasureNs2184 (hV ▸ hV' ▸ X'.matrix_linear_ne_zero_lem_712 :) z (hV ▸ hV' ▸ hz :) hε
  obtain ⟨j₁, h_step_hyp_53804, fibre⟩ := convex_measure_eq_lem_4922 hM X hε
  obtain ⟨j₂, h_le_hyp_1872, h_step_hyp_8008⟩ := convex_measure_eq_lem_4922 hM X.det_sum_exists_lem hε
  obtain ⟨θ, hθ, θ', h_step_hyp_27092, le⟩ := h_step_hyp_41538 (max h_step_hyp_9558 (max h_step_hyp_53804 h_le_hyp_1872)) (le_max_left _ _) (max j₁ j₂)
  obtain ⟨Φ, h_step_hyp_13610, pos, var, -⟩ := fibre _ (le_max_left j₁ j₂) _ (le_max_of_le_right (le_max_left h_step_hyp_53804 h_le_hyp_1872)) θ hθ
  obtain ⟨Ψ, h_step_hyp_40564, pos', var', -⟩ := h_step_hyp_8008 _ (le_max_right j₁ j₂) _ (le_max_of_le_right (le_max_right h_step_hyp_53804 h_le_hyp_1872)) θ' h_step_hyp_27092
  rw [← convex_measure_eq_lem_6286 hM, ← convex_measure_eq_lem_2188 hM, ← h_step_hyp_13610, ← h_step_hyp_40564] at le
  exact ⟨Φ, Ψ, fun Z => convex_measure_le_lem_40 (pos Z) hε.le, var, fun Z => convex_measure_le_lem_40 (pos' Z) hε.le, var', le⟩

end PlacedTensorLiouville.MatrixLinearNs370
