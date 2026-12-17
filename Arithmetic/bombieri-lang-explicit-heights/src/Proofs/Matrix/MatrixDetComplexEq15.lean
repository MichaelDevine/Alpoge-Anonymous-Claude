import Proofs.General.AuxLemmas407

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.MatrixDetNs34

theorem norm_eq_of_matrix_complex_lem_2 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (a : ℂ) (V : AuxStruct22 k) :
    aux_sym_1413 H (a • V) = ‖a‖ ^ 2 * aux_sym_1413 H V := by
  simp only [aux_sym_1413, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem matrix_eq_of_complex_lem_4 {k : ℕ} (c : Fin k → Fin k → ℂ) (V : AuxStruct22 k) :
    aux_sym_1413 (Matrix.of fun i j => (c i j + star (c j i)) / 2) V = aux_sym_1413 (Matrix.of c) V := by
  have key : ∀ i j, (star (V i) * ((c i j + star (c j i)) / 2 * V j)).re
      = ((star (V i) * (c i j * V j)).re + (star (V j) * (c j i * V i)).re) / 2 := by
    intro i j
    have h2 : (star (V i) * (star (c j i) * V j)).re = (star (V j) * (c j i * V i)).re := by
      rw [← Complex.conj_re]; congr 1; simp; ring
    rw [← h2, show star (V i) * ((c i j + star (c j i)) / 2 * V j)
      = (star (V i) * (c i j * V j) + star (V i) * (star (c j i) * V j)) / 2 by ring]
    simp [Complex.div_ofNat_re]
  simp only [aux_sym_1413, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Complex.re_sum, Pi.star_apply, key]
  simp only [add_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (star (V j) * (c j i * V i)).re / 2)]
  simp only [← Finset.sum_add_distrib]
  congr 1; ext i; congr 1; ext j; ring

theorem lt_of_matrix_complex_lem {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) {V : AuxStruct22 k} (hV : V ≠ 0) :
    0 < aux_sym_1413 H V :=
  (Complex.pos_iff.mp (hH.dotProduct_mulVec_pos hV)).1

private theorem complex_eq_of_matrix_lem_40 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian) (V : AuxStruct22 k) :
    star V ⬝ᵥ H *ᵥ V = (aux_sym_1413 H V : ℂ) := by
  have h := hH.star_dotProduct_mulVec_comm V V
  apply Complex.ext
  · simp [aux_sym_1413]
  · have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

theorem eq_of_matrix_complex_lem_198 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian) (V : AuxStruct22 k) :
    star (H *ᵥ V) ⬝ᵥ V = (aux_sym_1413 H V : ℂ) := by
  rw [star_mulVec, hH.eq, ← dotProduct_mulVec, complex_eq_of_matrix_lem_40 hH]

theorem eq_of_matrix_complex_lem_61 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) (V : AuxStruct22 k) :
    aux_sym_1413 H⁻¹ (H *ᵥ V) = aux_sym_1413 H V := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have : H⁻¹ *ᵥ (H *ᵥ V) = V := by rw [mulVec_mulVec, nonsing_inv_mul H hu, one_mulVec]
  unfold aux_sym_1413
  rw [this, eq_of_matrix_complex_lem_198 hH.isHermitian, Complex.ofReal_re]
  rfl

theorem norm_le_lem_248 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) (l V : AuxStruct22 k) :
    ‖star l ⬝ᵥ V‖ ^ 2 ≤ aux_sym_1413 H V * aux_sym_1413 H⁻¹ l := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have h_step_51623 : H⁻¹.IsHermitian := hH.isHermitian.inv
  set μ := H⁻¹ *ᵥ l
  have h1 : star μ ⬝ᵥ H *ᵥ V = star l ⬝ᵥ V := by
    rw [star_mulVec, h_step_51623.eq, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul H hu, one_mulVec]
  have h2 : aux_sym_1413 H μ = aux_sym_1413 H⁻¹ l := by
    have : H *ᵥ μ = l := by rw [mulVec_mulVec, mul_nonsing_inv H hu, one_mulVec]
    unfold aux_sym_1413; rw [this, star_mulVec, h_step_51623.eq, ← dotProduct_mulVec]
  have cs := hH.star_dotProduct_mulVec_mul_le μ V
  rw [h1, complex_eq_of_matrix_lem_40 hH.isHermitian, complex_eq_of_matrix_lem_40 hH.isHermitian, h2, Complex.star_def,
    Complex.conj_mul'] at cs
  have := (Complex.le_def.mp cs).1
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at this
  linarith

private theorem complex_eq_lem_755 {N : ℕ} (w : AuxStruct22 N) : (aux_sym_1914 w : ℂ) = star w ⬝ᵥ w := by
  simp only [aux_sym_1914, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast; rfl

private theorem norm_eq_of_complex_lem_43 {N : ℕ} (a : ℂ) (w : AuxStruct22 N) : aux_sym_1914 (a • w) = ‖a‖ ^ 2 * aux_sym_1914 w := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem complex_eq_lem_83 {N : ℕ} {x : AuxStruct22 N} (hx : x ≠ 0) (V : AuxStruct22 N) (a : ℂ) :
    aux_sym_1914 (a • (V - ((star x ⬝ᵥ V) / (aux_sym_1914 x : ℂ)) • x)) = aux_sym_1914 (a • x) * aux_decl_566 x V := by
  have hnx : 0 < aux_sym_1914 x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2) (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ i))
  rw [norm_eq_of_complex_lem_43, norm_eq_of_complex_lem_43, aux_decl_566]
  have hsub : aux_sym_1914 (V - ((star x ⬝ᵥ V) / (aux_sym_1914 x : ℂ)) • x) = aux_sym_1914 V - ‖star x ⬝ᵥ V‖ ^ 2 / aux_sym_1914 x := by
    apply Complex.ofReal_injective
    have hpV : star V ⬝ᵥ x = star (star x ⬝ᵥ V) := by
      rw [star_dotProduct]
    have hn : (aux_sym_1914 x : ℂ) ≠ 0 := by exact_mod_cast hnx.ne'
    rw [complex_eq_lem_755]
    simp only [star_sub, star_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hpV, ← complex_eq_lem_755]
    push_cast
    rw [← Complex.conj_mul', star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    ring
  rw [hsub]
  field_simp

theorem aux_eq_zero_lem_1850 (y V : AuxStruct22 1) : aux_decl_566 y V = 0 := by
  simp [aux_decl_566, aux_sym_1914, dotProduct, mul_pow]

end aux_sym_5167.AuxNs5459.MatrixDetNs34
