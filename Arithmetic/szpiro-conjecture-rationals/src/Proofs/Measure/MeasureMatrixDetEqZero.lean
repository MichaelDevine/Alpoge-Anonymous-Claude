module
public import Proofs.Measure.MeasureMatrixEnnreal
public import Proofs.Complex.SubgroupPrimeComplexEqZero

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem eq_zero_of_prime_lem_12 {M p : ℕ} [NeZero p] (hp : p.Prime)
    (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : AuxNs4803 f a)
    (hT : (⇑f ∣[(2 : ℤ)] matrixDef_349 p) ∣[(2 : ℤ)] ModularGroup.T = ⇑f ∣[(2 : ℤ)] matrixDef_349 p) :
    a 1 = 0 := by
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h_step_20161 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have aux_sym_6395 : (matrixDef_349 p).det.val = p := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, matrix_eq_lem_256, Matrix.det_fin_two]
  have aux_sym_2955 : ∀ z : ℍ, ((matrixDef_349 p • z : ℍ) : ℂ) = (z : ℂ) / p := fun z ↦ by
    rw [coe_smul_of_det_pos (aux_sym_6395 ▸ hpos)]
    simp [num, denom, matrix_eq_lem_256]
  have h_step_14951 : ∀ z : ℍ,
      (⇑f ∣[(2 : ℤ)] matrixDef_349 p) z = f (matrixDef_349 p • z) * (p : ℂ)⁻¹ := fun z ↦ by
    rw [ModularForm.slash_apply, aux_sym_6395]
    simp [σ, aux_sym_6395, hpos, denom, matrix_eq_lem_256]
    field_simp
  have hvadd : ∀ τ : ℍ, f ((((1 : ℤ) : ℝ) / p) +ᵥ τ) = f τ := fun τ ↦ by
    let w : ℍ := ⟨(p : ℂ) * τ, by simpa [hpos] using τ.im_pos⟩
    have e1 : matrixDef_349 p • w = τ := by
      ext
      rw [aux_sym_2955]
      simp [w]
      field_simp
    have e2 : matrixDef_349 p • ((1 : ℝ) +ᵥ w) = (((1 : ℤ) : ℝ) / p) +ᵥ τ := by
      ext
      rw [aux_sym_2955, coe_vadd, coe_vadd]
      simp [w]
      field_simp
    have h_step_53920 : denom (ModularGroup.T : GL (Fin 2) ℝ) (w : ℂ) = 1 := by
      rw [ModularGroup.denom_apply]
      simp [ModularGroup.coe_T]
    have h1 := congrFun hT w
    rw [ModularForm.SL_slash_apply, h_step_14951, h_step_14951, modular_T_smul, e1, e2] at h1
    rw [h_step_53920, one_zpow, mul_one] at h1
    exact mul_right_cancel₀ (inv_ne_zero h_step_20161) (by simpa using h1)
  have h₁ := coeff_eq_zero_of_prime_lem_2 hp f 1 (by exact_mod_cast hp.not_dvd_one) hvadd
  rw [hf 1] at h₁
  exact_mod_cast h₁

end AuxNs3019
