module

public import Proofs.CoreArithmetic.MatrixLinearNs458CoreArithmeticNs3616
public import Mathlib.NumberTheory.Modular

@[expose] public section

open scoped UpperHalfPlane MatrixGroups

namespace MatrixLinearNs458

private lemma abelian_heights_prop_of_matrix_lem_4 {A : Matrix (Fin 2) (Fin 2) ℤ} (g : SL(2, ℤ)) {τ : ℍ}
    (hτ : CoreArithmeticNs3616 A τ τ) :
    CoreArithmeticNs3616 ((g : Matrix (Fin 2) (Fin 2) ℤ) * A * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      (g • τ) (g • τ) := by
  obtain ⟨diff_det_eq_of_matrix_lem_6, heq⟩ := hτ
  refine ⟨by rwa [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
    Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one], ?_⟩
  have hg : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have supp_deg_mem_lem := UpperHalfPlane.coe_specialLinearGroup_apply g τ
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at supp_deg_mem_lem
  have hD : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
    intro hD
    have core_arithmetic_eq_of_has_deriv_lem := (g • τ).im_pos
    rw [← UpperHalfPlane.coe_im, supp_deg_mem_lem, hD, div_zero] at core_arithmetic_eq_of_has_deriv_lem
    simp at core_arithmetic_eq_of_has_deriv_lem
  rw [supp_deg_mem_lem, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  field_simp
  linear_combination ((g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0) ^ 2 * heq

private lemma matrix_linear_ne_zero_of_matrix_lem_18 {B : Matrix (Fin 2) (Fin 2) ℤ} (hs : ∀ s : ℤ, B ≠ s • 1)
    {z : ℍ} (h : (B 0 0 : ℂ) * z + B 0 1 = (B 1 0 * z + B 1 1) * z) :
    B 1 0 ≠ 0 ∧ 4 * ((B 1 0 : ℝ) ^ 2 * z.im ^ 2) =
      4 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) - (B 0 0 + B 1 1) ^ 2 := by
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  have hy := z.im_pos
  have hx : (B 0 0 : ℝ) - B 1 1 = 2 * B 1 0 * z.re := by
    have h' : ((B 0 0 : ℝ) - B 1 1 - 2 * B 1 0 * z.re) * z.im = 0 := by linear_combination core_arithmetic_eq_of_has_deriv_lem
    linarith [(mul_eq_zero.mp h').resolve_right hy.ne']
  refine ⟨fun hc => hs (B 0 0) ?_, ?_⟩
  · rw [hc, Int.cast_zero, mul_zero, zero_mul, sub_eq_zero] at hx
    have hb : (B 0 1 : ℝ) = 0 := by
      rw [hc, Int.cast_zero] at core_arithmetic_eq_of_has_deriv_lem_2
      linear_combination core_arithmetic_eq_of_has_deriv_lem_2 - z.re * hx
    have hx' : B 0 0 = B 1 1 := by exact_mod_cast hx
    have hb' : B 0 1 = 0 := by exact_mod_cast hb
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, hx', hb']
  · linear_combination (4 * (B 1 0 : ℝ)) * core_arithmetic_eq_of_has_deriv_lem_2 + ((B 0 0 : ℝ) - B 1 1 - 2 * B 1 0 * z.re) * hx

theorem matrix_ne_zero_lem_50 {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hs : ∀ s : ℤ, A ≠ s • 1) {τ : ℍ} (hτ : CoreArithmeticNs3616 A τ τ) :
    ∃ g : SL(2, ℤ),
      CoreArithmeticNs3616 ((g : Matrix (Fin 2) (Fin 2) ℤ) * A * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
        (g • τ) (g • τ) ∧
      ((g : Matrix (Fin 2) (Fin 2) ℤ) * A * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 ≠ 0 ∧
      3 * (((g : Matrix (Fin 2) (Fin 2) ℤ) * A *
        ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 0) ^ 2 ≤ 4 * A.det := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  have hC := abelian_heights_prop_of_matrix_lem_4 g hτ
  have diff_det_eq_of_matrix_lem_6 : ((g : Matrix (Fin 2) (Fin 2) ℤ) * A *
      ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)).det = A.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
  have hsB : ∀ s : ℤ, (g : Matrix (Fin 2) (Fin 2) ℤ) * A *
      ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ≠ s • 1 := by
    intro s hB
    refine hs s ?_
    have hA : A = ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        ((g : Matrix (Fin 2) (Fin 2) ℤ) * A * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) *
        (g : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.mul_one]
    rw [hA, hB, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  obtain ⟨hc, hsq⟩ := matrix_linear_ne_zero_of_matrix_lem_18 hsB hC.2
  refine ⟨g, hC, hc, ?_⟩
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
  rw [← diff_det_eq_of_matrix_lem_6, Matrix.det_fin_two]
  set B := (g : Matrix (Fin 2) (Fin 2) ℤ) * A * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
  have key : (3 : ℝ) * (B 1 0 : ℝ) ^ 2 ≤ ((4 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) : ℤ) : ℝ) := by
    push_cast
    nlinarith [sq_nonneg ((B 0 0 + B 1 1 : ℤ) : ℝ), sq_nonneg ((B 1 0 : ℤ) : ℝ)]
  exact_mod_cast key

theorem det_ne_zero_of_matrix_lem_36 {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hs : ∀ s : ℤ, A ≠ s • 1) {τ : ℍ} (hτ : CoreArithmeticNs3616 A τ τ) :
    A 1 0 ≠ 0 ∧ A.trace ^ 2 < 4 * A.det := by
  obtain ⟨hc, heq⟩ := matrix_linear_ne_zero_of_matrix_lem_18 hs hτ.2
  refine ⟨hc, ?_⟩
  have hpos : (0 : ℝ) < 4 * ((A 1 0 : ℝ) ^ 2 * τ.im ^ 2) := by
    have : (0 : ℝ) < (A 1 0 : ℝ) ^ 2 := by positivity
    have := τ.im_pos
    positivity
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  have : ((A 0 0 + A 1 1) ^ 2 : ℝ) < 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by linarith
  exact_mod_cast this

end MatrixLinearNs458
