import Proofs.Matrix.MatrixDetComplex4
import Proofs.Measure.MeasureMatrixDetEq7

noncomputable section

open Matrix

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3344.AuxNs2236.MatrixTraceNs7

open aux_sym_5167.AuxNs5459
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MatrixDetNs36
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MeasureMatrixNs5

private theorem linear_map_complex_eq_lem_3 {N P R : ℕ} {s : Fin R → AuxStruct22 N} {w : Fin R → AuxStruct22 P}
    (aux_sym_5181 : ∀ d : AuxStruct22 R, ∑ i, d i • w i = 0 → ∑ i, d i • s i = 0) :
    ∃ G : AuxStruct22 P →ₗ[ℂ] AuxStruct22 N, ∀ d : AuxStruct22 R, G (∑ i, d i • w i) = ∑ i, d i • s i := by
  set W := Fintype.linearCombination ℂ w with hW
  set F := Fintype.linearCombination ℂ s with hF
  have hle : LinearMap.ker W ≤ LinearMap.ker F := fun d hd => by
    simp only [LinearMap.mem_ker, hW, hF, Fintype.linearCombination_apply] at hd ⊢
    exact aux_sym_5181 d hd
  obtain ⟨G, hG⟩ := LinearMap.exists_extend ((LinearMap.ker W).liftQ F hle ∘ₗ W.quotKerEquivRange.symm.toLinearMap)
  refine ⟨G, fun d => ?_⟩
  have h1 := LinearMap.congr_fun hG ⟨W d, LinearMap.mem_range_self W d⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply] at h1
  simpa only [hW, hF, Fintype.linearCombination_apply] using h1

private theorem eq_of_matrix_complex_lem_41 {N P : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin P) ℂ) (v : AuxStruct22 P) : aux_sym_1413 (Gᴴ * H * G) v = aux_sym_1413 H (G *ᵥ v) := by
  unfold aux_sym_1413
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem eq_of_matrix_complex_lem_99 {N P R : ℕ} (G : Matrix (Fin N) (Fin P) ℂ) (w : Fin R → AuxStruct22 P)
    (h : Matrix (Fin R) (Fin R) ℂ) : G * matrixComplexSumDef_7 w h * Gᴴ = matrixComplexSumDef_7 (fun i => G *ᵥ w i) h := by
  unfold matrixComplexSumDef_7
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

theorem trace_sum_eq_of_matrix_lem_7 {N P R n : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    {h : Matrix (Fin R) (Fin R) ℂ} {u : AuxStruct22 P} {s : Fin R → AuxStruct22 N} {w : Fin R → AuxStruct22 P}
    {c : Fin n → AuxStruct22 R} (hu : aux_sym_1914 u = 1) (hH : H.IsHermitian) (hh : h.IsHermitian)
    (aux_sym_5181 : ∀ d : AuxStruct22 R, ∑ i, d i • w i = 0 → ∑ i, d i • s i = 0)
    (hu0 : ∃ d : AuxStruct22 R, ∑ i, d i • w i = u ∧ H *ᵥ ∑ i, d i • s i = 0)
    (hb : ∀ ξ : AuxStruct22 P, ξ ⬝ᵥ u = 0 → aux_sym_1914 (fun j => ξ ⬝ᵥ ∑ i, c j i • w i) = aux_sym_1413 h fun i => ξ ⬝ᵥ w i) :
    ∑ j, aux_sym_1413 H (∑ i, c j i • s i) = (H * matrixComplexSumDef_7 s h).trace.re := by
  classical
  obtain ⟨G, hG⟩ := linear_map_complex_eq_lem_3 aux_sym_5181
  set aux_sym_1905 := LinearMap.toMatrix' G with h_step_40784
  have h_step_22868 : ∀ v, aux_sym_1905 *ᵥ v = G v := fun v => LinearMap.toMatrix'_mulVec G v
  have h_step_4985 : ∀ i, aux_sym_1905 *ᵥ w i = s i := fun i => by
    have := hG (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    rw [h_step_22868, this]
  obtain ⟨d, hdu, h_step_39596⟩ := hu0
  have h_step_47210 : (aux_sym_1905ᴴ * H * aux_sym_1905).IsHermitian := isHermitian_conjTranspose_mul_mul aux_sym_1905 hH
  have h_step_55924 : (aux_sym_1905ᴴ * H * aux_sym_1905) *ᵥ u = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h_step_22868, ← hdu, hG, h_step_39596, Matrix.mulVec_zero]
  have key := trace_sum_eq_of_matrix_lem_3 hu h_step_47210 h_step_55924 hh hb
  have hL : ∀ j, aux_sym_1413 (aux_sym_1905ᴴ * H * aux_sym_1905) (∑ i, c j i • w i) = aux_sym_1413 H (∑ i, c j i • s i) := fun j => by
    rw [eq_of_matrix_complex_lem_41, h_step_22868, hG]
  simp only [hL] at key
  rw [key, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    eq_of_matrix_complex_lem_99]
  simp only [h_step_4985]

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3344.AuxNs2236.MatrixTraceNs7
