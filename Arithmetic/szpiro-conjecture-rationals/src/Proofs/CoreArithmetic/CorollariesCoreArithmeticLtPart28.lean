module
public import Proofs.ConvexMeasure.CorollariesNormIntegral

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def IsCoreArithmeticLtPred58 (h i : ℕ) (τ : ℍ) : ℍ := ofComplex (((τ : ℂ) + i) / h)

theorem core_arithmetic_eq_lem_17812 {h : ℕ} (hh : 0 < h) (i : ℕ) (τ : ℍ) :
    (IsCoreArithmeticLtPred58 h i τ : ℂ) = ((τ : ℂ) + i) / h := by
  have core_arithmetic_eq_of_has_deriv_lem : 0 < (((τ : ℂ) + i) / h).im := by
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    simp only [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero, coe_im]
    exact div_pos τ.im_pos hh'
  simp [IsCoreArithmeticLtPred58, ofComplex_apply_of_im_pos core_arithmetic_eq_of_has_deriv_lem]

theorem core_arithmetic_eq_of_matrix_lem_588 {h i j : ℕ} (hh : 0 < h) {γ δ : SL(2, ℤ)}
    (hm : !![1, (i : ℤ); 0, (h : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (j : ℤ); 0, (h : ℤ)]) (τ : ℍ) :
    IsCoreArithmeticLtPred58 h i (γ • τ) = δ • IsCoreArithmeticLtPred58 h j τ := by
  have matrix_linear_eq_lem_8896 := congrFun (congrFun hm 0) 0
  have h_eq_hyp_6922 := congrFun (congrFun hm 0) 1
  have artin_galois_ne_zero_lem_828 := congrFun (congrFun hm 1) 0
  have h_eq_hyp_3380 := congrFun (congrFun hm 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at matrix_linear_eq_lem_8896 h_eq_hyp_6922 artin_galois_ne_zero_lem_828 h_eq_hyp_3380
  have hD : ((γ 1 0 : ℂ) * τ + γ 1 1) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
    simpa [UpperHalfPlane.denom] using this
  apply UpperHalfPlane.ext
  rw [core_arithmetic_eq_lem_17812 hh, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, core_arithmetic_eq_lem_17812 hh]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  have h_step_hyp_52662 : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h_eq_hyp_9470 : δ 1 1 = γ 1 1 - j * γ 1 0 := by
    apply mul_left_cancel₀ h_step_hyp_52662
    linear_combination -h_eq_hyp_3380 + (j : ℤ) * artin_galois_ne_zero_lem_828
  have h_le_hyp_2986 : ((δ 0 0 : ℤ) : ℂ) = γ 0 0 + i * γ 1 0 := by exact_mod_cast matrix_linear_eq_lem_8896.symm
  have matrix_linear_le_lem_1420 : ((δ 1 0 : ℤ) : ℂ) = h * γ 1 0 := by exact_mod_cast artin_galois_ne_zero_lem_828.symm
  have core_arithmetic_eq_lem_17624 : ((δ 1 1 : ℤ) : ℂ) = γ 1 1 - j * γ 1 0 := by exact_mod_cast h_eq_hyp_9470
  have h_step_hyp_62632 : (h : ℂ) * (δ 0 1 : ℤ) = γ 0 1 + i * γ 1 1 - (γ 0 0 + i * γ 1 0) * j := by
    rw [← matrix_linear_eq_lem_8896] at h_eq_hyp_6922
    exact_mod_cast (by linear_combination -h_eq_hyp_6922 : (h : ℤ) * δ 0 1 = γ 0 1 + i * γ 1 1 - (γ 0 0 + i * γ 1 0) * j)
  have hE : ((δ 1 0 : ℤ) : ℂ) * (((τ : ℂ) + j) / h) + (δ 1 1 : ℤ) = (γ 1 0 : ℂ) * τ + γ 1 1 := by
    rw [matrix_linear_le_lem_1420, core_arithmetic_eq_lem_17624]
    field_simp
    ring
  rw [hE, h_le_hyp_2986]
  have hD' : (τ : ℂ) * γ 1 0 + γ 1 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  rw [h_step_hyp_62632]
  field_simp
  ring

end Corollaries
