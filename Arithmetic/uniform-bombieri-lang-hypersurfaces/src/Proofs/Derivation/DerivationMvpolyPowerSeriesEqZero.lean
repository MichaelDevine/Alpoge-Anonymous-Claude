import Mathlib
import Proofs.NumberField.NumberFieldDerivationMvpoly12
import Proofs.Derivation.DerivationMvpolyPowerSeriesEq2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.M.AuxNs5747

open MvPolynomial aux_sym_8266 aux_sym_8266.M aux_sym_8266.M.DerivationMvpolyNs13

open MvPolynomial aux_sym_8266 aux_sym_8266.M aux_sym_8266.M.DerivationMvpolyNs13

theorem aux_eq_zero_lem_46 (p r c : Fin 3) : V ℚ p (aux_sym_2822 ℚ r c) = 0 := by
  have hl : ∀ q : Fin 3, V ℚ q (X 0) = 0 := by
    intro q; fin_cases q <;> simp [V, aux_sym_5869, aux_sym_10169, aux_sym_5288]
  have ha : ∀ q : Fin 3, V ℚ q (X 1) = 0 := by
    intro q; fin_cases q <;> simp [V, aux_sym_5869, aux_sym_10169, aux_sym_5288]
  have h2 : V ℚ p (2 : auxDef_8039 ℚ) = 0 := aux_decl_328 ℚ _
  fin_cases r <;> fin_cases c <;>
    simp [aux_sym_2822, matrixDef_123, aux_sym_2906, aux_sym_2453, aux_sym_6285, Derivation.leibniz, hl, ha, h2]

theorem aux_eq_zero_lem_638 (j : ℕ) : ∀ (p m c : Fin 3), V ℚ p (matrixDef_248 j m c) = 0 := by
  induction j with
  | zero =>
    intro p m c
    by_cases aux_sym_2239 : m = c
    · subst aux_sym_2239; simp [matrixDef_248]
    · simp [matrixDef_248, aux_sym_2239]
  | succ j ih =>
    intro p m c
    simp only [matrixDef_248, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, map_add, map_sum,
      Derivation.leibniz, aux_sym_5726, ih, aux_eq_zero_lem_46, smul_zero, add_zero, Finset.sum_const_zero,
      map_zero, mul_zero]


theorem aux_lem_20322 (b : auxDef_8039 ℚ) (j : ℕ) :
    ((j.factorial : ℚ)⁻¹) • (D ℚ)^[j + 1] b =
      ((j : auxDef_8039 ℚ) + 1) * (((j + 1).factorial : ℚ)⁻¹ • (D ℚ)^[j + 1] b) := by
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
  congr 1
  rw [show ((j : auxDef_8039 ℚ) + 1) = algebraMap ℚ (auxDef_8039 ℚ) ((j + 1 : ℕ) : ℚ) by simp, ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  have h1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : ((j.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

open MvPolynomial aux_sym_8266 aux_sym_8266.M

section G
variable {aux_sym_10288 K : Type} [Field aux_sym_10288] [Field K] [Algebra aux_sym_10288 K]

theorem eq_of_derivation_matrix_lem_4 (aux_sym_4684 : Derivation aux_sym_10288 K K) (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map aux_sym_4684 = A.map aux_sym_4684 * B + A * B.map aux_sym_4684 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem eq_of_derivation_matrix_lem_2 (aux_sym_4684 : Derivation aux_sym_10288 K K) (l : K) (n : Fin 3 → K) (aux_sym_10453 : Matrix (Fin 3) (Fin 3) K)
    (h2 : ∀ i, (aux_sym_3295 aux_sym_4684 l n * aux_sym_10453) i 2 = aux_sym_1652 aux_sym_4684 l (aux_sym_1652 aux_sym_4684 l (aux_sym_1652 aux_sym_4684 l n)) i)
    (h0 : ∀ r, aux_sym_10453 r 0 = ![0, 1, 0] r) (h1 : ∀ r, aux_sym_10453 r 1 = ![0, 0, 1] r) :
    (aux_sym_3295 aux_sym_4684 l n).map aux_sym_4684 - aux_sym_4684 l • (aux_sym_10372 l * aux_sym_3295 aux_sym_4684 l n) = aux_sym_3295 aux_sym_4684 l n * aux_sym_10453 := by
  ext i j
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h0, aux_sym_3295, aux_sym_1652, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h1, aux_sym_3295, aux_sym_1652, Matrix.mulVec, dotProduct]
  · show _ = (aux_sym_3295 aux_sym_4684 l n * aux_sym_10453) i 2
    rw [h2 i]
    simp [Matrix.mul_apply, Fin.sum_univ_three, aux_sym_3295, aux_sym_1652, Matrix.mulVec, dotProduct]

end G


end aux_sym_8266.M.AuxNs5747

namespace aux_sym_8266.M

open MvPolynomial aux_sym_8266.M.AuxNs5747

theorem aux_lem_13056 : auxDef_6824 := by
  intro k j
  ext m c
  simp [aux_sym_8266.M.AuxNs5747.aux_eq_zero_lem_638]

theorem aux_lem_13511 : powerSeriesDef_14 := by
  intro b
  refine ⟨PowerSeries.ext fun j => ?_, PowerSeries.ext fun j => ?_⟩
  · simp only [derivationPowerSeriesCoeffDef, powerSeriesDef_30, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, Derivation.map_smul,
      ← Function.iterate_succ_apply' (D ℚ)]
    rw [aux_lem_20322 b j, mul_comm]
  · simp only [powerSeriesDef_30, PowerSeries.coeff_mk, PowerSeries.coeff_derivative,
      ← Function.iterate_succ_apply (D ℚ)]
    rw [aux_lem_20322 b j, mul_comm]

theorem aux_lem_17102 : derivationMatrixDetDef_16 := by
  intro aux_sym_10288 K _ _ _ aux_sym_4684 l l' n n' aux_sym_6395 hyp
  set AuxStruct196 := aux_sym_3295 aux_sym_4684 l n with h_step_10881
  set h_step_35413 := aux_sym_3295 aux_sym_4684 l' n' with h_step_16000
  set v := aux_sym_1652 aux_sym_4684 l (aux_sym_1652 aux_sym_4684 l (aux_sym_1652 aux_sym_4684 l n))
  have hU : IsUnit AuxStruct196.det := isUnit_iff_ne_zero.mpr aux_sym_6395
  let aux_sym_10453 : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r j => (![![0, 1, 0] r, ![0, 0, 1] r, (AuxStruct196⁻¹.mulVec v) r] : Fin 3 → K) j
  have hS0 : ∀ r, aux_sym_10453 r 0 = ![0, 1, 0] r := fun r => rfl
  have hS1 : ∀ r, aux_sym_10453 r 1 = ![0, 0, 1] r := fun r => rfl
  have hcol : ∀ (A : Matrix (Fin 3) (Fin 3) K) i, (A * aux_sym_10453) i 2 = (A.mulVec (AuxStruct196⁻¹.mulVec v)) i := by
    intro A i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, aux_sym_10453]
  have hT : AuxStruct196.map aux_sym_4684 - aux_sym_4684 l • (aux_sym_10372 l * AuxStruct196) = AuxStruct196 * aux_sym_10453 := by
    apply eq_of_derivation_matrix_lem_2 aux_sym_4684 l n aux_sym_10453 _ hS0 hS1
    intro i
    rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hT' : h_step_35413.map aux_sym_4684 - aux_sym_4684 l' • (aux_sym_10372 l' * h_step_35413) = h_step_35413 * aux_sym_10453 := by
    apply eq_of_derivation_matrix_lem_2 aux_sym_4684 l' n' aux_sym_10453 _ hS0 hS1
    intro i
    rw [hcol, Matrix.inv_def, Matrix.smul_mulVec, Matrix.mulVec_smul, ← hyp, smul_smul,
      Ring.inverse_mul_cancel _ hU, one_smul]
  set Ps := h_step_35413 * AuxStruct196⁻¹
  have hPN : Ps * AuxStruct196 = h_step_35413 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]
  have key : Ps.map aux_sym_4684 * AuxStruct196 = (aux_sym_4684 l' • (aux_sym_10372 l' * Ps) - aux_sym_4684 l • (Ps * aux_sym_10372 l)) * AuxStruct196 := by
    have e1 := eq_of_derivation_matrix_lem_4 aux_sym_4684 Ps AuxStruct196
    rw [hPN] at e1
    have e2 : h_step_35413.map aux_sym_4684 = aux_sym_4684 l' • (aux_sym_10372 l' * h_step_35413) + h_step_35413 * aux_sym_10453 := by rw [← hT']; abel
    have aux_sym_7858 : AuxStruct196.map aux_sym_4684 = aux_sym_4684 l • (aux_sym_10372 l * AuxStruct196) + AuxStruct196 * aux_sym_10453 := by rw [← hT]; abel
    rw [aux_sym_7858, e2, Matrix.mul_add, ← Matrix.mul_assoc Ps AuxStruct196 aux_sym_10453, hPN, Matrix.mul_smul] at e1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (aux_sym_10372 l') Ps AuxStruct196, hPN,
      Matrix.mul_assoc Ps (aux_sym_10372 l) AuxStruct196]
    rw [← sub_eq_zero] at e1 ⊢
    rw [← neg_eq_zero, ← e1]
    abel
  have := congrArg (· * AuxStruct196⁻¹) key
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU] using this

end aux_sym_8266.M
