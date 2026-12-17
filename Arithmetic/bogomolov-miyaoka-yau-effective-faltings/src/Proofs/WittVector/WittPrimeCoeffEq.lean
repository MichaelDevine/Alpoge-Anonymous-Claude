module

public import Proofs.WittVector.WittNumberFieldPlace9

public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

private lemma coeff_of_witt_lem_6 (x : WittVector p k) (m : ℕ) : (x ^ m).coeff 0 = x.coeff 0 ^ m := by
  simpa using map_pow WittVector.constantCoeff x m

variable [CharP k p]

private lemma coeff_eq_of_witt_lem_28 (hW : wittPrimeCoeffDef_22) (x y : WittVector p k) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [(hW p k x y).2, CharP.cast_eq_zero, zero_mul, zero_mul, add_zero]

private lemma eq_of_witt_coeff_lem (hW : wittPrimeCoeffDef_22) {x y : WittVector p k} (hx : x.coeff 0 ≠ 0)
    (hy : y.coeff 0 ≠ 0) : coeffDef_21 p (x * y) = coeffDef_21 p x + coeffDef_21 p y := by
  simp only [coeffDef_21, coeff_eq_of_witt_lem_28 hW, WittVector.mul_coeff_zero]
  field_simp
  ring

private lemma eq_of_witt_coeff_lem_2 (hW : wittPrimeCoeffDef_22) {x : WittVector p k} (hx : x.coeff 0 ≠ 0) (m : ℕ) :
    coeffDef_21 p (x ^ m) = m * coeffDef_21 p x := by
  induction m with
  | zero => simp [coeffDef_21]
  | succ m ih =>
    rw [pow_succ, eq_of_witt_coeff_lem hW (by rw [coeff_of_witt_lem_6]; exact pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem aux_lem_25668 : auxDef_8441 := by
  intro hW p _ k _ _ u y y' ρ m n hu hρ hy
  have hy₀ : y.coeff 0 * y'.coeff 0 = u.coeff 0 := by rw [← WittVector.mul_coeff_zero, hy]
  have hy0 : y.coeff 0 ≠ 0 := left_ne_zero_of_mul (hy₀ ▸ hu)
  have h_step_44101 : y'.coeff 0 ≠ 0 := right_ne_zero_of_mul (hy₀ ▸ hu)
  have h_step_8417 : ρ.coeff 0 * u.coeff 0 ^ m = u.coeff 0 ^ n * y.coeff 0 := by
    rw [← coeff_of_witt_lem_6, ← coeff_of_witt_lem_6, ← WittVector.mul_coeff_zero,
      ← WittVector.mul_coeff_zero, hρ]
  have h_step_22640 : ρ.coeff 0 ≠ 0 := by
    rintro h
    rw [h, zero_mul] at h_step_8417
    exact mul_ne_zero (pow_ne_zero _ hu) hy0 h_step_8417.symm
  have hL := congrArg (coeffDef_21 p) hρ
  rw [eq_of_witt_coeff_lem hW h_step_22640 (by rw [coeff_of_witt_lem_6]; exact pow_ne_zero _ hu),
    eq_of_witt_coeff_lem hW (by rw [coeff_of_witt_lem_6]; exact pow_ne_zero _ hu) hy0,
    eq_of_witt_coeff_lem_2 hW hu, eq_of_witt_coeff_lem_2 hW hu] at hL
  have h_step_4030 : coeffDef_21 p ρ = (n - m) * coeffDef_21 p u + coeffDef_21 p y := by linear_combination hL
  rw [h_step_4030]
  simp only [coeffDef_21]
  rw [← hy₀]
  field_simp
  ring

end aux_sym_5167.aux_sym_3096.AuxNs150
