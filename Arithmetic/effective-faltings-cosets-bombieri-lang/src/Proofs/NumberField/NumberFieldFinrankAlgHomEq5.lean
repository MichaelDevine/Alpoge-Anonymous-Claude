module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank23
public import Proofs.NumberField.NumberFieldPlaceFinrankEq12

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 NumberField Height Module

private theorem finrank_alg_hom_eq_lem_22 (K F : Type) [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (z : K) :
    logHeight₁ (algebraMap K F z) = finrank K F * logHeight₁ z := by
  have aux_sym_7047 : (fun i => algebraMap K F (![z, 1] i)) = ![algebraMap K F z, 1] := by
    funext i
    fin_cases i <;> simp
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_mulHeight,
    mulHeight₁_eq_mulHeight, ← aux_sym_7047, aux_sym_5167.AuxNs191.AuxNs380.finrank_alg_hom_eq_lem_13, Real.log_pow]

theorem aux_lem_15509 : numberFieldAlgHomDef_4 := by
  intro K F _ _ _ _ _ z
  have _ : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hk : (0 : ℝ) < finrank K F := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, finrank_alg_hom_eq_lem_22, ← Module.finrank_mul_finrank ℚ K F]
  push_cast
  rw [mul_comm (finrank ℚ K : ℝ)]
  exact mul_div_mul_left _ _ hk.ne'

end AuxNs3019
