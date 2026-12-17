module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def complexDef_398 (h i : ℕ) (τ : ℍ) : ℍ := ofComplex (((τ : ℂ) + i) / h)

theorem complex_eq_lem_522 {h : ℕ} (hh : 0 < h) (i : ℕ) (τ : ℍ) :
    (complexDef_398 h i τ : ℂ) = ((τ : ℂ) + i) / h := by
  have aux_sym_6739 : 0 < (((τ : ℂ) + i) / h).im := by
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    simp only [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero, coe_im]
    exact div_pos τ.im_pos hh'
  simp [complexDef_398, ofComplex_apply_of_im_pos aux_sym_6739]

theorem eq_of_matrix_lem_611 {h i j : ℕ} (hh : 0 < h) {γ δ : SL(2, ℤ)}
    (hm : !![1, (i : ℤ); 0, (h : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (j : ℤ); 0, (h : ℤ)]) (τ : ℍ) :
    complexDef_398 h i (γ • τ) = δ • complexDef_398 h j τ := by
  have aux_sym_6981 := congrFun (congrFun hm 0) 0
  have h_step_39727 := congrFun (congrFun hm 0) 1
  have aux_sym_10327 := congrFun (congrFun hm 1) 0
  have h_step_19138 := congrFun (congrFun hm 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at aux_sym_6981 h_step_39727 aux_sym_10327 h_step_19138
  have hD : ((γ 1 0 : ℂ) * τ + γ 1 1) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
    simpa [UpperHalfPlane.denom] using this
  apply UpperHalfPlane.ext
  rw [complex_eq_lem_522 hh, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, complex_eq_lem_522 hh]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  have h_step_46627 : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h_step_54080 : δ 1 1 = γ 1 1 - j * γ 1 0 := by
    apply mul_left_cancel₀ h_step_46627
    linear_combination -h_step_19138 + (j : ℤ) * aux_sym_10327
  have h_step_10996 : ((δ 0 0 : ℤ) : ℂ) = γ 0 0 + i * γ 1 0 := by exact_mod_cast aux_sym_6981.symm
  have aux_sym_6475 : ((δ 1 0 : ℤ) : ℂ) = h * γ 1 0 := by exact_mod_cast aux_sym_10327.symm
  have aux_sym_7589 : ((δ 1 1 : ℤ) : ℂ) = γ 1 1 - j * γ 1 0 := by exact_mod_cast h_step_54080
  have h_step_55453 : (h : ℂ) * (δ 0 1 : ℤ) = γ 0 1 + i * γ 1 1 - (γ 0 0 + i * γ 1 0) * j := by
    rw [← aux_sym_6981] at h_step_39727
    exact_mod_cast (by linear_combination -h_step_39727 : (h : ℤ) * δ 0 1 = γ 0 1 + i * γ 1 1 - (γ 0 0 + i * γ 1 0) * j)
  have hE : ((δ 1 0 : ℤ) : ℂ) * (((τ : ℂ) + j) / h) + (δ 1 1 : ℤ) = (γ 1 0 : ℂ) * τ + γ 1 1 := by
    rw [aux_sym_6475, aux_sym_7589]
    field_simp
    ring
  rw [hE, h_step_10996]
  have hD' : (τ : ℂ) * γ 1 0 + γ 1 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  rw [h_step_55453]
  field_simp
  ring

end AuxNs3019
