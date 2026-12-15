module
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNatPart4
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceEq

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities

namespace CoreArithmeticNs2134

theorem core_arithmetic_eq_lem_7336 (r A : ℕ) :
    (1 : ℝ) - 1 / ((2 * (8 * r * (A + 1)) : ℕ) : ℝ) = 1 - absDef_56 r A / 2 := by
  unfold absDef_56
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  push_cast
  rw [div_div, mul_comm (2 : ℝ)]

end CoreArithmeticNs2134

open CoreArithmeticNs2134 in
theorem nat_deg_eq_lem_194 : CoreArithmeticNs2134 := by
  intro Cb S hB hS f H k A hsep hr hH hk hF X
  have hL : IsLogCoprimeSeparableNeZeroPred (3 * f.natDegree) (1 / 4) A := Arithmetic2.LinearRecurrenceNs154.linear_recurrence_prop_lem_22 (by omega) hF
  have h_dvd_hyp_98 : 8 ≤ 8 * f.natDegree * (A + 1) := by
    have := Nat.mul_le_mul hr (Nat.succ_le_succ (Nat.zero_le A))
    nlinarith
  have h_eq_hyp_1326 := hS f H k (8 * f.natDegree * (A + 1)) (Cb f.natDegree H A) hsep hr hH hk h_dvd_hyp_98
    (hB f H A hsep hr hH hL) X
  rw [core_arithmetic_eq_lem_7336] at h_eq_hyp_1326
  exact h_eq_hyp_1326

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
