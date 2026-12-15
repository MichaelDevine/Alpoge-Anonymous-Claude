module

public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

private lemma coeff_eq_of_witt_prime_lem_8 (x : WittVector p k) (m : ℕ) : (x ^ m).coeff 0 = x.coeff 0 ^ m := by
  simpa using map_pow WittVector.constantCoeff x m

variable [CharP k p]

private lemma coeff_eq_of_witt_lem_64 (hW : IsWittPrimeCoeffEqPred2) (x y : WittVector p k) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [(hW p k x y).2, CharP.cast_eq_zero, zero_mul, zero_mul, add_zero]

private lemma witt_subspace_eq_of_witt_coeff_lem (hW : IsWittPrimeCoeffEqPred2) {x y : WittVector p k} (hx : x.coeff 0 ≠ 0)
    (hy : y.coeff 0 ≠ 0) : coeffDef_40 p (x * y) = coeffDef_40 p x + coeffDef_40 p y := by
  simp only [coeffDef_40, coeff_eq_of_witt_lem_64 hW, WittVector.mul_coeff_zero]
  field_simp
  ring

private lemma witt_subspace_eq_of_witt_coeff_lem_2 (hW : IsWittPrimeCoeffEqPred2) {x : WittVector p k} (hx : x.coeff 0 ≠ 0) (m : ℕ) :
    coeffDef_40 p (x ^ m) = m * coeffDef_40 p x := by
  induction m with
  | zero => simp [coeffDef_40]
  | succ m ih =>
    rw [pow_succ, witt_subspace_eq_of_witt_coeff_lem hW (by rw [coeff_eq_of_witt_prime_lem_8]; exact pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem coeff_eq_lem_782 : IsWittSubspaceEqPred938 := by
  intro hW p _ k _ _ u y y' ρ m n hu hρ hy
  have hy₀ : y.coeff 0 * y'.coeff 0 = u.coeff 0 := by rw [← WittVector.mul_coeff_zero, hy]
  have hy0 : y.coeff 0 ≠ 0 := left_ne_zero_of_mul (hy₀ ▸ hu)
  have h_ne_zero_hyp_1612 : y'.coeff 0 ≠ 0 := right_ne_zero_of_mul (hy₀ ▸ hu)
  have h_le_hyp_2296 : ρ.coeff 0 * u.coeff 0 ^ m = u.coeff 0 ^ n * y.coeff 0 := by
    rw [← coeff_eq_of_witt_prime_lem_8, ← coeff_eq_of_witt_prime_lem_8, ← WittVector.mul_coeff_zero,
      ← WittVector.mul_coeff_zero, hρ]
  have h_lt_hyp_894 : ρ.coeff 0 ≠ 0 := by
    rintro h
    rw [h, zero_mul] at h_le_hyp_2296
    exact mul_ne_zero (pow_ne_zero _ hu) hy0 h_le_hyp_2296.symm
  have hL := congrArg (coeffDef_40 p) hρ
  rw [witt_subspace_eq_of_witt_coeff_lem hW h_lt_hyp_894 (by rw [coeff_eq_of_witt_prime_lem_8]; exact pow_ne_zero _ hu),
    witt_subspace_eq_of_witt_coeff_lem hW (by rw [coeff_eq_of_witt_prime_lem_8]; exact pow_ne_zero _ hu) hy0,
    witt_subspace_eq_of_witt_coeff_lem_2 hW hu, witt_subspace_eq_of_witt_coeff_lem_2 hW hu] at hL
  have h_step_hyp_4592 : coeffDef_40 p ρ = (n - m) * coeffDef_40 p u + coeffDef_40 p y := by linear_combination hL
  rw [h_step_hyp_4592]
  simp only [coeffDef_40]
  rw [← hy₀]
  field_simp
  ring

end Arithmetic2.CurveReduction.WittSubspaceNs32
