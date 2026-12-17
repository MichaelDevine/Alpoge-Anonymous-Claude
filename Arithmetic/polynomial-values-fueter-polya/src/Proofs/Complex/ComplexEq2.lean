module
public import Proofs.PowerSeries.PowerSeriesZmodComplex
public import Proofs.LinearMap.LinearMapComplexFilterEq

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Complex Real

theorem aux_eq_lem_7045 (τ : ℍ) : aux_sym_2315 τ = linIndepComplexDef_8 τ 1 one_ne_zero := by
  simp [aux_sym_2315, linIndepComplexDef_8]

theorem complex_eq_lem_166 (τ : ℍ) : complexDef_157 τ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ := by
  rw [complexDef_157, aux_eq_lem_7045, complex_eq_lem_87]
  ring

theorem complex_eq_lem_381 (τ : ℍ) : complexDef_214 τ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ := by
  rw [complexDef_214, aux_eq_lem_7045, complex_eq_lem_267]
  ring

theorem complex_eq_lem_548 (τ : ℍ) :
    complexDef_55 τ = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [complexDef_55, complex_eq_lem_166, complex_eq_lem_381, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem aux_ne_zero_lem_948 (τ : ℍ) : complexDef_55 τ ≠ 0 := by
  rw [complex_eq_lem_548]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_ne_zero)))
    (ModularForm.discriminant_ne_zero τ)

end AuxNs3019
