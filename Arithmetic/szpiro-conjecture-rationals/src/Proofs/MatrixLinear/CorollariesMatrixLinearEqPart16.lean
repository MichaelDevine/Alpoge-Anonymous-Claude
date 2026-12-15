module
public import Proofs.MatrixLinear.CorollariesMatrixDet92
public import Proofs.CoreArithmetic.CorollariesCoeffEqZero

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem matrix_linear_eq_zero_of_prime_lem_4 {M p : ℕ} [NeZero p] (hp : p.Prime)
    (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : CoreArithmeticNs2810 f a)
    (hT : (⇑f ∣[(2 : ℤ)] matrixDetDef_92 p) ∣[(2 : ℤ)] ModularGroup.T = ⇑f ∣[(2 : ℤ)] matrixDetDef_92 p) :
    a 1 = 0 := by
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h_lt_hyp_808 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have diff_det_eq_of_matrix_lem_6 : (matrixDetDef_92 p).det.val = p := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, matrix_eq_lem_2212, Matrix.det_fin_two]
  have supp_deg_mem_lem : ∀ z : ℍ, ((matrixDetDef_92 p • z : ℍ) : ℂ) = (z : ℂ) / p := fun z ↦ by
    rw [coe_smul_of_det_pos (diff_det_eq_of_matrix_lem_6 ▸ hpos)]
    simp [num, denom, matrix_eq_lem_2212]
  have h_step_hyp_16958 : ∀ z : ℍ,
      (⇑f ∣[(2 : ℤ)] matrixDetDef_92 p) z = f (matrixDetDef_92 p • z) * (p : ℂ)⁻¹ := fun z ↦ by
    rw [ModularForm.slash_apply, diff_det_eq_of_matrix_lem_6]
    simp [σ, diff_det_eq_of_matrix_lem_6, hpos, denom, matrix_eq_lem_2212]
    field_simp
  have hvadd : ∀ τ : ℍ, f ((((1 : ℤ) : ℝ) / p) +ᵥ τ) = f τ := fun τ ↦ by
    let w : ℍ := ⟨(p : ℂ) * τ, by simpa [hpos] using τ.im_pos⟩
    have e1 : matrixDetDef_92 p • w = τ := by
      ext
      rw [supp_deg_mem_lem]
      simp [w]
      field_simp
    have e2 : matrixDetDef_92 p • ((1 : ℝ) +ᵥ w) = (((1 : ℤ) : ℝ) / p) +ᵥ τ := by
      ext
      rw [supp_deg_mem_lem, coe_vadd, coe_vadd]
      simp [w]
      field_simp
    have h_step_hyp_60940 : denom (ModularGroup.T : GL (Fin 2) ℝ) (w : ℂ) = 1 := by
      rw [ModularGroup.denom_apply]
      simp [ModularGroup.coe_T]
    have h1 := congrFun hT w
    rw [ModularForm.SL_slash_apply, h_step_hyp_16958, h_step_hyp_16958, modular_T_smul, e1, e2] at h1
    rw [h_step_hyp_60940, one_zpow, mul_one] at h1
    exact mul_right_cancel₀ (inv_ne_zero h_lt_hyp_808) (by simpa using h1)
  have h₁ := coeff_eq_zero_of_prime_lem_2 hp f 1 (by exact_mod_cast hp.not_dvd_one) hvadd
  rw [hf 1] at h₁
  exact_mod_cast h₁

end Corollaries
