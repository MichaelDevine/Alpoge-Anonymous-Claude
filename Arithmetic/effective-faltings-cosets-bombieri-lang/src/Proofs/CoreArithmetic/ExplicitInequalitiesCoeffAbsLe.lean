module
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrenceNs52

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial

namespace CoreArithmeticNs1048

private lemma coeff_abs_le_lem_38 {f : ℤ[X]} {r H : ℕ} (hr : 1 ≤ r) (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) :
    |f.coeff i| ≤ ((r * H : ℕ) : ℤ) :=
  (hH i).trans (by exact_mod_cast Nat.le_mul_of_pos_left H hr)

private lemma deriv_coeff_le_of_abs_lem {f : ℤ[X]} {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) :
    |(derivative f).coeff i| ≤ ((f.natDegree * H : ℕ) : ℤ) := by
  rw [coeff_derivative]
  by_cases hi : f.natDegree < i + 1
  · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul, abs_zero]
    positivity
  · rw [not_lt] at hi
    have h1 : |((i : ℤ) + 1)| = ((i + 1 : ℕ) : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      ring
    have h2 : ((i + 1 : ℕ) : ℤ) ≤ (f.natDegree : ℤ) := by exact_mod_cast hi
    calc |f.coeff (i + 1) * ((i : ℤ) + 1)| = |f.coeff (i + 1)| * ((i + 1 : ℕ) : ℤ) := by
          rw [abs_mul, h1]
      _ ≤ (H : ℤ) * (f.natDegree : ℤ) :=
          mul_le_mul (hH _) h2 (by positivity) (by positivity)
      _ = ((f.natDegree * H : ℕ) : ℤ) := by push_cast; ring

private lemma exp_le_lem_332 (r H : ℕ) :
    (r + (r - 1)).factorial * (r * H) ^ (r + (r - 1)) ≤ discrNatDegAbsDef r H := by
  unfold discrNatDegAbsDef
  have hle : r + (r - 1) ≤ 2 * r := by omega
  refine Nat.mul_le_mul (Nat.factorial_le hle) ?_
  calc (r * H) ^ (r + (r - 1)) ≤ (r * H + 1) ^ (r + (r - 1)) := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ (r * H + 1) ^ (2 * r) := Nat.pow_le_pow_right (Nat.succ_pos _) hle

end CoreArithmeticNs1048

open CoreArithmeticNs1048 in
theorem core_arithmetic_eq_lem_8602 (hB : LinearRecurrenceNs52) (hA : MatrixLinearNs1350) : CoreArithmeticNs1048 := by
  intro f hsep hr H hH
  obtain ⟨coeff_ne_zero_of_val_lem, u, w, huw⟩ := hB f hsep hr
  refine ⟨u, w, _, coeff_ne_zero_of_val_lem, ?_, huw⟩
  have hD := hA f (derivative f) f.natDegree (f.natDegree - 1) (f.natDegree * H) le_rfl
    (natDegree_derivative_le f) (coeff_abs_le_lem_38 hr hH) (deriv_coeff_le_of_abs_lem hH)
  exact hD.trans (by exact_mod_cast exp_le_lem_332 f.natDegree H)

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
