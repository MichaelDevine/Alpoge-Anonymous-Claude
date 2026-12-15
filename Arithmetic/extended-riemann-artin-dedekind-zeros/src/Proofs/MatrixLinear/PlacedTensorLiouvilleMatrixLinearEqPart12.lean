module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure428Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure366Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section WittSubspaceNs806
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) (c c' : CoreArithmeticNs2430 M)
theorem matrix_linear_eq_lem_8456 (z z' : M.F) (q : ℕ) : convexMeasureDef_428 (z ⊞₂ z') q = convexMeasureDef_428 z q ⊞₂ convexMeasureDef_684 fun _ => z' := by
  rw [convexMeasureDef_428, convexMeasureDef_428, convex_measure_eq_lem_5040]; simp only [FilteredRingGrading.convex_measure_eq_lem_6664]
theorem matrix_linear_mem_lem_226 (z z' : M.F) (q : ℕ) : dist (convexMeasureDef_428 z q) (convexMeasureDef_428 z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [sqrt_eq_lem_28, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
theorem matrix_linear_eq_lem_8654 (z z' : M.F) (q : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    convexMeasureDef_428 (polynomial_rings_eq_lem_2166 z z' t) q = polynomial_rings_eq_lem_2166 (convexMeasureDef_428 z q) (convexMeasureDef_428 z' q) t := by
  rw [convexMeasureDef_428, convexMeasureDef_428, convexMeasureDef_428, convex_measure_eq_lem_4880 _ _ ht]; congr 1; funext i
  exact convex_measure_eq_lem_2566 (FilteredRingGrading.cont_eq_lem_338 ((i : ℕ) : ℝ)) z z' ht
theorem CoreArithmeticNs2430.matrix_linear_le_lem_572 {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.convex_measure_eq_lem_120 p).schemes_curves_eq_lem_2 = (c.convex_measure_eq_lem_120 p').schemes_curves_eq_lem_2 := by
  refine FilteredRingGrading.convex_measure_eq_lem_4284 _ fun a => ?_
  rw [FilteredRingGrading.convex_measure_eq_lem_1800]
  show ConvexMeasureNs826.matrixLinearDef_900 ((c.step a).convex_measure_eq_lem_120 p') = ConvexMeasureNs826.matrixLinearDef_900 ((c.step a).convex_measure_eq_lem_120 p)
  rw [MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp', MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp]
theorem CoreArithmeticNs2430.tendsto_le_lem_40 : 0 ≤ c.matrix_linear_le_lem_12 := integral_nonneg fun a => (c.step a).tendsto_le_lem_40
include hg
theorem MatrixLinearNs1896.tendsto_eq_lem_384 (z : M.F) : Tendsto (fun q : ℕ => (tensorLiouvilleDef_126 (convexMeasureDef_428 z q) (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q)) -
    tensorLiouvilleDef_126 (convexMeasureDef_428 (0 : M.F) q) (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q))) / q) atTop (𝓝 (𝔟.convex_measure_le_lem_46 g z)) := 𝔟.tendsto_eq_lem_204 hg z
theorem CoreArithmeticNs2430.tendsto_eq_lem_384 (z : M.F) : Tendsto (fun q : ℕ => (tensorLiouvilleDef_126 (convexMeasureDef_428 z q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) -
    tensorLiouvilleDef_126 (convexMeasureDef_428 (0 : M.F) q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) / q) atTop (𝓝 (c.convex_measure_le_lem_46 g z)) :=
  (c.tendsto_integral_le_of_matrix_det_lem hg z).congr fun q => by rw [integral_div, ← (c.integral_eq_of_matrix_lem hg z q).2]
theorem MatrixLinearNs1896.matrix_linear_eq_lem_8522 {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) : 𝔟.convex_measure_le_lem_46 g z = 𝔟.matrixDef_630 g z R := 𝔟.convex_measure_eq_lem_4134 hg hz
theorem CoreArithmeticNs2430.matrix_linear_eq_lem_8522 {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) : c.convex_measure_le_lem_46 g z = c.matrixDef_630 g z R := by
  unfold CoreArithmeticNs2430.convex_measure_le_lem_46 CoreArithmeticNs2430.matrixDef_630; congr 1; funext a; rw [(c.step a).convex_measure_eq_lem_4134 hg hz]
theorem MatrixLinearNs1896.integral_eq_lem_246 (z : M.F) :
    𝔟.convex_measure_le_lem_46 g z = ∫ θ in (0 : ℝ)..1, 𝔟.convex_measure_le_lem_46 g ((z.convex_measure_eq_lem_126 θ).convex_measure_prop_lem 1 0 one_pos) := 𝔟.integrable_mono_integral_eq_lem hg z
theorem MatrixLinearNs1896.matrix_linear_eq_zero_lem_292 : 𝔟.convex_measure_le_lem_46 g 0 = 0 := 𝔟.tendsto_eq_zero_lem_8 hg
theorem MatrixLinearNs1896.matrix_linear_eq_lem_2216 (z : M.F) (a : ℝ) : 𝔟.convex_measure_le_lem_46 g (z.convex_measure_eq_lem_126 a) = 𝔟.convex_measure_le_lem_46 g z + a * 𝔟.artinGaloisDef_56 :=
  𝔟.convex_measure_eq_of_matrix_det_lem_28 hg hg (m := a * 𝔟.artinGaloisDef_56) fun q => by rw [𝔟.convex_measure_eq_of_det_lem_4 hg]
theorem MatrixLinearNs1896.matrix_linear_eq_lem_1028 (S : M.Sub Unit) (z : M.F) : (MatrixLinearNs1896.const S).convex_measure_le_lem_46 g z = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) z := by
  simpa [MatrixLinearNs1896.tendsto_eq_zero_lem_8 _ hg] using MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_28 (MatrixLinearNs1896.const S) (𝔠 := MatrixLinearNs1896.const S) hg hg (z := 0) (z' := z)
    (m := tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) z) fun q => by rw [MatrixLinearNs1896.convex_measure_eq_of_det_lem_10 hg, MatrixLinearNs1896.matrix_integral_eq_zero_lem, zero_add]
theorem MatrixLinearNs1896.matrix_linear_le_lem_8 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.convex_measure_le_lem_46 g z ≤ 𝔟.convex_measure_le_lem_46 g z' := 𝔟.convex_measure_eq_zero_lem_886 hg h
theorem MatrixLinearNs1896.matrix_linear_le_lem_1258 (h_eq_hyp_258 : h_step_hyp_22880 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.convex_measure_le_lem_46 g z - h_step_hyp_22880.convex_measure_le_lem_46 g z ≤ 𝔟.convex_measure_le_lem_46 g z' - h_step_hyp_22880.convex_measure_le_lem_46 g z' := by
  have t := fun (𝔞 : MatrixLinearNs1896 M) (y : M.F) => 𝔞.tendsto_eq_lem_204 hg y
  refine le_of_tendsto_of_tendsto' ((t 𝔟 z).sub (t h_step_hyp_22880 z)) ((t 𝔟 z').sub (t h_step_hyp_22880 z')) fun q => ?_
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [MatrixLinearNs1896.convex_measure_le_lem_3918 𝔟 h_step_hyp_22880 (g := g) h_eq_hyp_258 h q]) q.cast_nonneg
theorem MatrixLinearNs1896.matrix_linear_eq_of_matrix_det_lem_120 {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.convex_measure_le_lem_46 g' z = 𝔟.convex_measure_le_lem_46 g z := by
  simpa using 𝔟.convex_measure_eq_of_matrix_det_lem_28 hg hg' (m := 0) fun q => by simp [𝔟.convex_measure_eq_of_matrix_det_lem_8 hg hg' h z q]
theorem MatrixLinearNs1896.matrix_linear_eq_lem_6754 {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.convex_measure_le_lem_46 g z = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g))) z := by
  have hp : matrixMatrixDef_62 g ≠ 0 := fun h => hg (by
    simp only [matrixMatrixDef_62, Prod.mk_eq_zero, neg_eq_zero] at h; rw [Matrix.det_fin_two, h.1, h.2]; ring)
  obtain ⟨y, rfl⟩ : ∃ y : M.F, z = y.convex_measure_eq_lem_126 a :=
    ⟨z.convex_measure_eq_lem_126 (-a), by rw [FilteredRingGrading.convex_measure_eq_lem_364, neg_add_cancel, FilteredRingGrading.convex_measure_eq_lem_2798]⟩
  simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_self] at h₀ h₁
  rw [MatrixLinearNs1896.matrix_linear_eq_lem_2216 hg 𝔟, 𝔟.convex_measure_eq_lem_2680 hg (fun b hb => top_unique (h₀.symm.le.trans (y.anti hb)))
    (fun b hb => by simpa using h₁ (b + a) (by linarith)), FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_lem_3758]
  show _ = _ + a * ConvexMeasureNs826.matrixLinearDef_900 (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)); rw [MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp]
set_option linter.unusedSectionVars false in
theorem MatrixLinearNs1896.convex_measure_eq_lem_2664 (γ : GL (Fin 2) K) (z : M.F) : (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).convex_measure_le_lem_46 (g * γ) z = 𝔟.convex_measure_le_lem_46 g z := by
  simp only [MatrixLinearNs1896.convex_measure_le_lem_46, MatrixLinearNs1896.convex_measure_eq_of_matrix_lem_134]
theorem MatrixLinearNs1896.convex_measure_eq_lem_1708 {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (z : M.F) :
    (𝔟.hom φ).convex_measure_le_lem_46 g (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ z) = 𝔟.convex_measure_le_lem_46 g z := by
  simpa using 𝔟.convex_measure_eq_of_matrix_det_lem_28 (𝔠 := 𝔟.hom φ) hg hg (m := 0) fun q => by simp [𝔟.convex_measure_prop_lem_486 φ hφ z q]
omit hg in
theorem MatrixLinearNs1896.matrix_linear_eq_lem_13182 (Λ : ConvexMeasureNs412 K) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).convex_measure_le_lem_46 (matrixDef_26 s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.convex_measure_le_lem_46 (matrixDef_26 (Λ.up 1 s)) z := by
  have hd : ∀ t : OnePoint K, (matrixDef_26 t).det ≠ 0 := fun t => by rw [det_ne_zero_lem_108]; exact one_ne_zero
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).tendsto_eq_lem_204 (hd s) ((Λ.q : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m Λ.q_pos) tendsto_id))
    (((𝔟.tendsto_eq_lem_204 (hd (Λ.up 1 s)) z).const_mul (Λ.q : ℝ)).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [Function.comp_def, MatrixLinearNs1896.convex_measure_eq_lem_802]
  push_cast
  field_simp
end WittSubspaceNs806
end ConvexMeasureNs2026
end PlacedTensorLiouville
