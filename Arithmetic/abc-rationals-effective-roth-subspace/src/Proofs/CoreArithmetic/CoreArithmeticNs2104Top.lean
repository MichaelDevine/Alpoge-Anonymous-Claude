import Proofs.WittSubspace.WittSubspaceNs878MvpolyPolyDeriv
import Proofs.CoreArithmetic.CoreArithmeticNs3170WittSubspaceLe

noncomputable section

namespace ExplicitBounds.CountingFieldsBounds.CoreArithmeticNs2104

def top (g : ℕ) (L Λ : ℝ) : ℕ := ⌊2 * Real.exp Λ * (g * (L + 1))⌋₊

def IsLogNeZeroPred (N : ℕ) (Λ : ℝ) (z : ℤ) : Option (Bool × Fin (N + 1)) :=
  if z = 0 then none else
    some (decide (0 < z), ⟨min N ⌊2 * Real.exp Λ * Real.log |(z : ℝ)|⌋₊, Nat.lt_succ_of_le
        (min_le_left _ _)⟩)

theorem exp_abs_le_lem_34 {g : ℕ} {L Λ : ℝ} (hΛ : 0 ≤ Λ) {z z' : ℤ}
    (hz : |(z : ℝ)| ≤ Real.exp (g * (L + 1))) (hz' : |(z' : ℝ)| ≤ Real.exp (g * (L + 1)))
    (h : IsLogNeZeroPred (top g L Λ) Λ z = IsLogNeZeroPred (top g L Λ) Λ z') :
    |(z : ℝ) - z'| ≤ Real.exp (-Λ) * |(z : ℝ)| := by
  by_cases h0 : z = 0
  · have h_deriv_hyp_28 : z' = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      simp [IsLogNeZeroPred, h0, coeff_ne_zero_of_val_lem] at h
    simp [h0, h_deriv_hyp_28]
  have h_deriv_hyp_28 : z' ≠ 0 := by
    intro coeff_ne_zero_of_val_lem
    simp [IsLogNeZeroPred, h0, coeff_ne_zero_of_val_lem] at h
  simp only [IsLogNeZeroPred, h0, h_deriv_hyp_28, if_false, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨hs, hb⟩ := h
  have ha : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs h0
    exact_mod_cast this
  have ha' : (1 : ℝ) ≤ |(z' : ℝ)| := by
    have : (1 : ℤ) ≤ |z'| := Int.one_le_abs h_deriv_hyp_28
    exact_mod_cast this
  have hp : 0 < |(z : ℝ)| := by linarith
  have hp' : 0 < |(z' : ℝ)| := by linarith
  have hc : 0 < 2 * Real.exp Λ := by positivity
  have hu : 0 ≤ Real.log |(z : ℝ)| := Real.log_nonneg ha
  have hu' : 0 ≤ Real.log |(z' : ℝ)| := Real.log_nonneg ha'
  have hcu : 0 ≤ 2 * Real.exp Λ * Real.log |(z : ℝ)| := by positivity
  have h_card_le_hyp_372 : 0 ≤ 2 * Real.exp Λ * Real.log |(z' : ℝ)| := by positivity
  have htop : ∀ y : ℝ, 0 < y → y ≤ Real.exp (g * (L + 1)) →
      ⌊2 * Real.exp Λ * Real.log y⌋₊ ≤ top g L Λ := fun y hy hyb =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp hy).2 hyb) hc.le)
  rw [min_eq_right (htop _ hp hz), min_eq_right (htop _ hp' hz')] at hb
  have f1 := Nat.floor_le hcu
  have f2 := Nat.lt_floor_add_one (2 * Real.exp Λ * Real.log |(z : ℝ)|)
  have h_log_le_hyp_674 := Nat.floor_le h_card_le_hyp_372
  have h_log_le_hyp_206 := Nat.lt_floor_add_one (2 * Real.exp Λ * Real.log |(z' : ℝ)|)
  rw [hb] at f1 f2
  set d := Real.log |(z' : ℝ)| - Real.log |(z : ℝ)| with hd
  have key : 2 * Real.exp Λ * |d| < 1 := by
    rw [show 2 * Real.exp Λ * |d| = |2 * Real.exp Λ * d| by rw [abs_mul, abs_of_pos hc], hd,
      mul_sub]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hE : Real.exp (-Λ) * Real.exp Λ = 1 := by rw [← Real.exp_add]; simp
  have has_deriv_eq_lem_62 : 2 * |d| ≤ Real.exp (-Λ) := by
    have h1 := mul_lt_mul_of_pos_left key (Real.exp_pos (-Λ))
    have h2 : Real.exp (-Λ) * (2 * Real.exp Λ * |d|) = 2 * |d| := by
      rw [show Real.exp (-Λ) * (2 * Real.exp Λ * |d|) = 2 * |d| *
          (Real.exp (-Λ) * Real.exp Λ) by ring, hE,
        mul_one]
    linarith
  have core_arithmetic_eq_lem_3242 : |d| ≤ 1 := by
    have : Real.exp (-Λ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith [abs_nonneg d]
  have h_abs_hyp_126 : |(z' : ℝ)| = |(z : ℝ)| * Real.exp d := by
    rw [hd, Real.exp_sub, Real.exp_log hp, Real.exp_log hp']
    field_simp
  have h_eq_hyp_1098 : |(z : ℝ) - z'| = |(|(z : ℝ)| - |(z' : ℝ)|)| := by
    rcases lt_or_gt_of_ne h0 with hn | hpos
    · have hn' : z' < 0 := by
        have : ¬ 0 < z' := by
          intro matrix_linear_eq_lem_13028
          have : decide (0 < z) = true := by rw [hs]; exact decide_eq_true matrix_linear_eq_lem_13028
          exact absurd (of_decide_eq_true this) (by omega)
        omega
      have r1 : (z : ℝ) < 0 := by exact_mod_cast hn
      have r2 : (z' : ℝ) < 0 := by exact_mod_cast hn'
      rw [abs_of_neg r1, abs_of_neg r2, ← abs_neg]
      ring_nf
    · have h_lt_hyp_1972 : 0 < z' := by
        have : decide (0 < z') = true := by rw [← hs]; exact decide_eq_true hpos
        exact of_decide_eq_true this
      have r1 : (0 : ℝ) < z := by exact_mod_cast hpos
      have r2 : (0 : ℝ) < z' := by exact_mod_cast h_lt_hyp_1972
      rw [abs_of_pos r1, abs_of_pos r2]
  rw [h_eq_hyp_1098, h_abs_hyp_126]
  calc |(|(z : ℝ)| - |(z : ℝ)| * Real.exp d)| = |(z : ℝ)| * |Real.exp d - 1| := by
        rw [show |(z : ℝ)| - |(z : ℝ)| * Real.exp d =
            -(|(z : ℝ)| * (Real.exp d - 1)) by ring, abs_neg, abs_mul,
          abs_abs]
    _ ≤ |(z : ℝ)| * (2 * |d|) :=
        mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le core_arithmetic_eq_lem_3242) (abs_nonneg _)
    _ ≤ |(z : ℝ)| * Real.exp (-Λ) := mul_le_mul_of_nonneg_left has_deriv_eq_lem_62 (abs_nonneg _)
    _ = Real.exp (-Λ) * |(z : ℝ)| := mul_comm _ _

end ExplicitBounds.CountingFieldsBounds.CoreArithmeticNs2104

end
