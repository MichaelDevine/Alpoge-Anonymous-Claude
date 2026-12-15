module
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrence126

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities

open Polynomial Arithmetic2.LinearRecurrenceNs154

namespace CoreArithmeticNs1272

theorem core_arithmetic_le_lem_1108 (r A : ℕ) : absDef_56 r (A : ℝ) = 1 / ((8 * r * (A + 1) : ℕ) : ℝ) := by
  unfold absDef_56
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  push_cast
  ring

theorem core_arithmetic_lt_lem_378 {r : ℕ} (hr : 1 ≤ r) (A : ℕ) : 0 < absDef_56 r (A : ℝ) := by
  rw [core_arithmetic_le_lem_1108]
  have : 0 < 8 * r * (A + 1) := Nat.mul_pos (Nat.mul_pos (by norm_num) hr) (Nat.succ_pos A)
  positivity

theorem core_arithmetic_le_lem_5784 {r : ℕ} (hr : 1 ≤ r) (A : ℕ) : absDef_56 r (A : ℝ) ≤ 1 / 2 := by
  rw [core_arithmetic_le_lem_1108]
  have h_dvd_hyp_98 : 2 ≤ 8 * r * (A + 1) := by nlinarith
  have h_eq_hyp_8048 : (2 : ℝ) ≤ ((8 * r * (A + 1) : ℕ) : ℝ) := by exact_mod_cast h_dvd_hyp_98
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end CoreArithmeticNs1272

open CoreArithmeticNs1272 in
theorem core_arithmetic_eq_lem_15480 (hS : CoreArithmeticNs346) (h3 : CombinatoricsGraphNs566) (hW : IsCardAbsLePred4) : CoreArithmeticNs1272 := by
  intro f H A hsep hr hH hL X
  have hC := hW (IsPrimeExistsPred164 f) (absDef_56 f.natDegree (A : ℝ)) (2 * H + 2) (linearRecurrenceDef_126 f.natDegree H A)
    (core_arithmetic_lt_lem_378 hr A) (core_arithmetic_le_lem_5784 hr A)
    (fun m s t hm hs hst ht => h3 f H A (2 * H + 2) hsep hr hH hL (hS f H hsep hH) m s t hm hs hst ht) X
  rw [core_arithmetic_le_lem_1108] at hC
  exact hC

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
