import Proofs.CoreArithmetic.CoreArithmeticNs2760MatrixSumMatrix
import Proofs.ConvexMeasure.ConvexMeasureNs284CoreArithmeticNePart2

noncomputable section

open Matrix

namespace Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1032.MatrixLinearNs882.MatrixLinearNs2502

open Arithmetic2.Hyperbolic
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.CoreArithmeticNs2760
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.ConvexMeasureNs284

private theorem sum_eq_lem_682 {N P R : ℕ} {s : Fin R → Space2 N} {w : Fin R → Space2 P}
    (det_exists_lem_30 : ∀ d : Space2 R, ∑ i, d i • w i = 0 → ∑ i, d i • s i = 0) :
    ∃ G : Space2 P →ₗ[ℂ] Space2 N, ∀ d : Space2 R, G (∑ i, d i • w i) = ∑ i, d i • s i := by
  set W := Fintype.linearCombination ℂ w with hW
  set F := Fintype.linearCombination ℂ s with hF
  have hle : LinearMap.ker W ≤ LinearMap.ker F := fun d hd => by
    simp only [LinearMap.mem_ker, hW, hF, Fintype.linearCombination_apply] at hd ⊢
    exact det_exists_lem_30 d hd
  obtain ⟨G, hG⟩ := LinearMap.exists_extend ((LinearMap.ker W).liftQ F hle ∘ₗ W.quotKerEquivRange.symm.toLinearMap)
  refine ⟨G, fun d => ?_⟩
  have h1 := LinearMap.congr_fun hG ⟨W d, LinearMap.mem_range_self W d⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply] at h1
  simpa only [hW, hF, Fintype.linearCombination_apply] using h1

private theorem matrix_linear_eq_of_matrix_lem_236 {N P : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin P) ℂ) (v : Space2 P) : convexMeasureDef_116 (Gᴴ * H * G) v = convexMeasureDef_116 H (G *ᵥ v) := by
  unfold convexMeasureDef_116
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem matrix_linear_eq_of_matrix_lem_460 {N P R : ℕ} (G : Matrix (Fin N) (Fin P) ℂ) (w : Fin R → Space2 P)
    (h : Matrix (Fin R) (Fin R) ℂ) : G * matrixSumMatrixDef_8 w h * Gᴴ = matrixSumMatrixDef_8 (fun i => G *ᵥ w i) h := by
  unfold matrixSumMatrixDef_8
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

theorem matrix_linear_prop_of_matrix_sum_lem_16 {N P R n : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    {h : Matrix (Fin R) (Fin R) ℂ} {u : Space2 P} {s : Fin R → Space2 N} {w : Fin R → Space2 P}
    {c : Fin n → Space2 R} (hu : matrixNormSumDef u = 1) (hH : H.IsHermitian) (hh : h.IsHermitian)
    (det_exists_lem_30 : ∀ d : Space2 R, ∑ i, d i • w i = 0 → ∑ i, d i • s i = 0)
    (hu0 : ∃ d : Space2 R, ∑ i, d i • w i = u ∧ H *ᵥ ∑ i, d i • s i = 0)
    (hb : ∀ ξ : Space2 P, ξ ⬝ᵥ u = 0 → matrixNormSumDef (fun j => ξ ⬝ᵥ ∑ i, c j i • w i) = convexMeasureDef_116 h fun i => ξ ⬝ᵥ w i) :
    ∑ j, convexMeasureDef_116 H (∑ i, c j i • s i) = (H * matrixSumMatrixDef_8 s h).trace.re := by
  classical
  obtain ⟨G, hG⟩ := sum_eq_lem_682 det_exists_lem_30
  set MatrixLinearNs556 := LinearMap.toMatrix' G with h_measurable_hyp_90
  have h_step_hyp_25874 : ∀ v, MatrixLinearNs556 *ᵥ v = G v := fun v => LinearMap.toMatrix'_mulVec G v
  have h_eq_hyp_838 : ∀ i, MatrixLinearNs556 *ᵥ w i = s i := fun i => by
    have := hG (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    rw [h_step_hyp_25874, this]
  obtain ⟨d, hdu, h_le_hyp_11054⟩ := hu0
  have h_lt_hyp_1960 : (MatrixLinearNs556ᴴ * H * MatrixLinearNs556).IsHermitian := isHermitian_conjTranspose_mul_mul MatrixLinearNs556 hH
  have h_eq_zero_hyp_164 : (MatrixLinearNs556ᴴ * H * MatrixLinearNs556) *ᵥ u = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h_step_hyp_25874, ← hdu, hG, h_le_hyp_11054, Matrix.mulVec_zero]
  have key := sum_eq_of_matrix_lem_152 hu h_lt_hyp_1960 h_eq_zero_hyp_164 hh hb
  have hL : ∀ j, convexMeasureDef_116 (MatrixLinearNs556ᴴ * H * MatrixLinearNs556) (∑ i, c j i • w i) = convexMeasureDef_116 H (∑ i, c j i • s i) := fun j => by
    rw [matrix_linear_eq_of_matrix_lem_236, h_step_hyp_25874, hG]
  simp only [hL] at key
  rw [key, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    matrix_linear_eq_of_matrix_lem_460]
  simp only [h_eq_hyp_838]

end Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1032.MatrixLinearNs882.MatrixLinearNs2502
