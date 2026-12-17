module
public import Proofs.LinearMap.LinearMapComplexFilterEq

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem aux_eq_lem_9020 (τ : ℍ) : linIndepComplexDef_8 τ 1 one_ne_zero = aux_sym_2315 τ := by
  unfold linIndepComplexDef_8 aux_sym_2315
  congr 1
  exact one_mul _

private theorem complex_eq_lem_669 (τ : ℍ) :
    complexDef_157 τ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ := by
  rw [complexDef_157, ← aux_eq_lem_9020, complex_eq_lem_87]
  field_simp

private theorem complex_eq_lem_706 (τ : ℍ) :
    complexDef_214 τ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ := by
  rw [complexDef_214, ← aux_eq_lem_9020, complex_eq_lem_267]
  field_simp

private theorem complex_eq_lem_531 (τ : ℍ) :
    complexDef_55 τ = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [complexDef_55, complex_eq_lem_669, complex_eq_lem_706,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem aux_lem_17339 : auxDef_3268 := by
  intro τ
  have hπ : (2 * (π : ℂ)) ^ 12 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_ne_zero))
  rw [aux_sym_4549, complex_eq_lem_531, complex_eq_lem_669, aux_sym_10519, mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ hπ

end AuxNs3019
