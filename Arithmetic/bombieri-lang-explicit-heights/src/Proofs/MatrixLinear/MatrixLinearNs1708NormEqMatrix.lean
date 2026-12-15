import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.MatrixLinearNs1708

theorem norm_eq_of_matrix_lem_16 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (a : ℂ) (V : Space2 k) :
    convexMeasureDef_116 H (a • V) = ‖a‖ ^ 2 * convexMeasureDef_116 H V := by
  simp only [convexMeasureDef_116, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem matrix_eq_lem_1032 {k : ℕ} (c : Fin k → Fin k → ℂ) (V : Space2 k) :
    convexMeasureDef_116 (Matrix.of fun i j => (c i j + star (c j i)) / 2) V = convexMeasureDef_116 (Matrix.of c) V := by
  have key : ∀ i j, (star (V i) * ((c i j + star (c j i)) / 2 * V j)).re
      = ((star (V i) * (c i j * V j)).re + (star (V j) * (c j i * V i)).re) / 2 := by
    intro i j
    have h2 : (star (V i) * (star (c j i) * V j)).re = (star (V j) * (c j i * V i)).re := by
      rw [← Complex.conj_re]; congr 1; simp; ring
    rw [← h2, show star (V i) * ((c i j + star (c j i)) / 2 * V j)
      = (star (V i) * (c i j * V j) + star (V i) * (star (c j i) * V j)) / 2 by ring]
    simp [Complex.div_ofNat_re]
  simp only [convexMeasureDef_116, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Complex.re_sum, Pi.star_apply, key]
  simp only [add_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (star (V j) * (c j i * V i)).re / 2)]
  simp only [← Finset.sum_add_distrib]
  congr 1; ext i; congr 1; ext j; ring

theorem matrix_linear_lt_of_matrix_lem_14 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) {V : Space2 k} (hV : V ≠ 0) :
    0 < convexMeasureDef_116 H V :=
  (Complex.pos_iff.mp (hH.dotProduct_mulVec_pos hV)).1

private theorem matrix_linear_eq_of_matrix_lem_504 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian) (V : Space2 k) :
    star V ⬝ᵥ H *ᵥ V = (convexMeasureDef_116 H V : ℂ) := by
  have h := hH.star_dotProduct_mulVec_comm V V
  apply Complex.ext
  · simp [convexMeasureDef_116]
  · have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

theorem matrix_linear_eq_of_matrix_lem_918 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian) (V : Space2 k) :
    star (H *ᵥ V) ⬝ᵥ V = (convexMeasureDef_116 H V : ℂ) := by
  rw [star_mulVec, hH.eq, ← dotProduct_mulVec, matrix_linear_eq_of_matrix_lem_504 hH]

theorem matrix_linear_eq_of_matrix_lem_326 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) (V : Space2 k) :
    convexMeasureDef_116 H⁻¹ (H *ᵥ V) = convexMeasureDef_116 H V := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have : H⁻¹ *ᵥ (H *ᵥ V) = V := by rw [mulVec_mulVec, nonsing_inv_mul H hu, one_mulVec]
  unfold convexMeasureDef_116
  rw [this, matrix_linear_eq_of_matrix_lem_918 hH.isHermitian, Complex.ofReal_re]
  rfl

theorem norm_sum_le_lem_128 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) (l V : Space2 k) :
    ‖star l ⬝ᵥ V‖ ^ 2 ≤ convexMeasureDef_116 H V * convexMeasureDef_116 H⁻¹ l := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have h_step_hyp_58324 : H⁻¹.IsHermitian := hH.isHermitian.inv
  set μ := H⁻¹ *ᵥ l
  have h1 : star μ ⬝ᵥ H *ᵥ V = star l ⬝ᵥ V := by
    rw [star_mulVec, h_step_hyp_58324.eq, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul H hu, one_mulVec]
  have h2 : convexMeasureDef_116 H μ = convexMeasureDef_116 H⁻¹ l := by
    have : H *ᵥ μ = l := by rw [mulVec_mulVec, mul_nonsing_inv H hu, one_mulVec]
    unfold convexMeasureDef_116; rw [this, star_mulVec, h_step_hyp_58324.eq, ← dotProduct_mulVec]
  have cs := hH.star_dotProduct_mulVec_mul_le μ V
  rw [h1, matrix_linear_eq_of_matrix_lem_504 hH.isHermitian, matrix_linear_eq_of_matrix_lem_504 hH.isHermitian, h2, Complex.star_def,
    Complex.conj_mul'] at cs
  have := (Complex.le_def.mp cs).1
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at this
  linarith

private theorem norm_eq_lem_468 {N : ℕ} (w : Space2 N) : (matrixNormSumDef w : ℂ) = star w ⬝ᵥ w := by
  simp only [matrixNormSumDef, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast; rfl

private theorem norm_ne_zero_lem_74 {N : ℕ} (a : ℂ) (w : Space2 N) : matrixNormSumDef (a • w) = ‖a‖ ^ 2 * matrixNormSumDef w := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem matrix_linear_eq_lem_1260 {N : ℕ} {x : Space2 N} (hx : x ≠ 0) (V : Space2 N) (a : ℂ) :
    matrixNormSumDef (a • (V - ((star x ⬝ᵥ V) / (matrixNormSumDef x : ℂ)) • x)) = matrixNormSumDef (a • x) * matrixNormDef x V := by
  have hnx : 0 < matrixNormSumDef x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2) (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ i))
  rw [norm_ne_zero_lem_74, norm_ne_zero_lem_74, matrixNormDef]
  have hsub : matrixNormSumDef (V - ((star x ⬝ᵥ V) / (matrixNormSumDef x : ℂ)) • x) = matrixNormSumDef V - ‖star x ⬝ᵥ V‖ ^ 2 / matrixNormSumDef x := by
    apply Complex.ofReal_injective
    have hpV : star V ⬝ᵥ x = star (star x ⬝ᵥ V) := by
      rw [star_dotProduct]
    have hn : (matrixNormSumDef x : ℂ) ≠ 0 := by exact_mod_cast hnx.ne'
    rw [norm_eq_lem_468]
    simp only [star_sub, star_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hpV, ← norm_eq_lem_468]
    push_cast
    rw [← Complex.conj_mul', star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    ring
  rw [hsub]
  field_simp

theorem matrix_linear_eq_zero_lem_1436 (y V : Space2 1) : matrixNormDef y V = 0 := by
  simp [matrixNormDef, matrixNormSumDef, dotProduct, mul_pow]

end Arithmetic2.Hyperbolic.MatrixLinearNs1708
