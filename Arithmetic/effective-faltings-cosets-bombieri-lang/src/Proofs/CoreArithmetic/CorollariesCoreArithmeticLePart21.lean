module

public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

public section

namespace Corollaries

open AbcStatement

private lemma core_arithmetic_le_lem_854 (hmul : ∀ m n : ℕ, naturalRadical (m * n) ≤ naturalRadical m * naturalRadical n) (x y w : ℤ) :
    coreArithmeticDef_1038 (x * y * w) ≤ coreArithmeticDef_1038 x * coreArithmeticDef_1038 y * coreArithmeticDef_1038 w := by
  simp only [coreArithmeticDef_1038, Int.natAbs_mul]
  exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))

private lemma core_arithmetic_le_lem_6232 (h_integral_hyp_2 : IsPolynomialRingsNeZeroPred26) (hprim : IsPrimeNeZeroPred6) {z r c : ℤ}
    {d n : ℕ} (hd : 1 ≤ d) (hz : z ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0)
    (h : z ^ d + r = c * (n.factorial : ℤ)) :
    Int.gcd (z ^ d) r * coreArithmeticDef_1038 (z ^ d / (Int.gcd (z ^ d) r : ℤ) * (r / (Int.gcd (z ^ d) r : ℤ)) *
      (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))) ≤
        z.natAbs * r.natAbs * (c.natAbs * 4 ^ n) := by
  obtain ⟨hmul, deriv_coeff_nat_deg_le_lem_6, hle, hmono⟩ := h_integral_hyp_2
  have hga : (Int.gcd (z ^ d) r : ℤ) ∣ z ^ d := Int.gcd_dvd_left ..
  have hgb : (Int.gcd (z ^ d) r : ℤ) ∣ r := Int.gcd_dvd_right ..
  have matrix_linear_mem_lem_2216 : (Int.gcd (z ^ d) r : ℤ) ∣ -(c * (n.factorial : ℤ)) := by
    rw [dvd_neg, ← h]
    exact dvd_add hga hgb
  have core_arithmetic_mem_lem_832 : -(c * (n.factorial : ℤ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hc (by exact_mod_cast n.factorial_ne_zero))
  have h₁ : coreArithmeticDef_1038 (z ^ d / (Int.gcd (z ^ d) r : ℤ)) ≤ z.natAbs :=
    calc coreArithmeticDef_1038 (z ^ d / (Int.gcd (z ^ d) r : ℤ)) ≤ coreArithmeticDef_1038 (z ^ d) :=
          hmono _ _ (Int.natAbs_dvd_natAbs.mpr (Int.ediv_dvd_of_dvd hga)) (by simp [hz])
      _ = naturalRadical z.natAbs := by rw [coreArithmeticDef_1038, Int.natAbs_pow, deriv_coeff_nat_deg_le_lem_6 _ _ hd]
      _ ≤ z.natAbs := hle _ (Int.natAbs_pos.mpr hz)
  have h₂ : Int.gcd (z ^ d) r * coreArithmeticDef_1038 (r / (Int.gcd (z ^ d) r : ℤ)) ≤ r.natAbs := by
    have hq : r / (Int.gcd (z ^ d) r : ℤ) ≠ 0 := by
      intro h0
      exact hr (by rw [← Int.mul_ediv_cancel' hgb, h0, mul_zero])
    calc Int.gcd (z ^ d) r * coreArithmeticDef_1038 (r / (Int.gcd (z ^ d) r : ℤ))
        ≤ Int.gcd (z ^ d) r * (r / (Int.gcd (z ^ d) r : ℤ)).natAbs :=
          Nat.mul_le_mul_left _ (hle _ (Int.natAbs_pos.mpr hq))
      _ = r.natAbs := by
          conv_rhs => rw [← Int.mul_ediv_cancel' hgb]
          rw [Int.natAbs_mul, Int.natAbs_natCast]
  have h₃ : coreArithmeticDef_1038 (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)) ≤ c.natAbs * 4 ^ n :=
    calc coreArithmeticDef_1038 (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))
        ≤ coreArithmeticDef_1038 (-(c * (n.factorial : ℤ))) :=
          hmono _ _ (Int.natAbs_dvd_natAbs.mpr (Int.ediv_dvd_of_dvd matrix_linear_mem_lem_2216)) (by simpa using core_arithmetic_mem_lem_832)
      _ ≤ naturalRadical c.natAbs * naturalRadical n.factorial := by
          simpa [coreArithmeticDef_1038, Int.natAbs_mul] using hmul c.natAbs n.factorial
      _ ≤ c.natAbs * 4 ^ n :=
          Nat.mul_le_mul (hle _ (Int.natAbs_pos.mpr hc))
            (hprim _ _ n.factorial_ne_zero fun p hp hpd => (hp.dvd_factorial).mp hpd)
  calc Int.gcd (z ^ d) r * coreArithmeticDef_1038 (z ^ d / (Int.gcd (z ^ d) r : ℤ) *
        (r / (Int.gcd (z ^ d) r : ℤ)) * (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)))
      ≤ Int.gcd (z ^ d) r * (coreArithmeticDef_1038 (z ^ d / (Int.gcd (z ^ d) r : ℤ)) *
          coreArithmeticDef_1038 (r / (Int.gcd (z ^ d) r : ℤ)) *
          coreArithmeticDef_1038 (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))) :=
        Nat.mul_le_mul_left _ (core_arithmetic_le_lem_854 hmul _ _ _)
    _ = coreArithmeticDef_1038 (z ^ d / (Int.gcd (z ^ d) r : ℤ)) *
          (Int.gcd (z ^ d) r * coreArithmeticDef_1038 (r / (Int.gcd (z ^ d) r : ℤ))) *
          coreArithmeticDef_1038 (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)) := by ring
    _ ≤ z.natAbs * r.natAbs * (c.natAbs * 4 ^ n) := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃

private lemma core_arithmetic_le_lem_2140 {ε K M g R X : ℝ} (hε : 0 < ε) (hM : 0 < M) (hg : 1 ≤ g)
    (hR : 0 ≤ R) (hX : g * R ≤ X) (h : M ≤ K * g * R ^ (1 + ε)) : M ≤ K * X ^ (1 + ε) := by
  have hb : g * R ^ (1 + ε) ≤ X ^ (1 + ε) :=
    calc g * R ^ (1 + ε) ≤ g ^ (1 + ε) * R ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hg (by linarith)) (by positivity)
      _ = (g * R) ^ (1 + ε) := (Real.mul_rpow (by positivity) hR).symm
      _ ≤ X ^ (1 + ε) := Real.rpow_le_rpow (by positivity) hX (by linarith)
  have hK : 0 ≤ K := by
    by_contra hK
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hK).le (by positivity : 0 ≤ g * R ^ (1 + ε))
    rw [← mul_assoc] at this
    linarith
  calc M ≤ K * (g * R ^ (1 + ε)) := by rwa [← mul_assoc]
    _ ≤ K * X ^ (1 + ε) := mul_le_mul_of_nonneg_left hb hK

theorem core_arithmetic_eq_lem_18414 : IsPolynomialRingsLtPred46 := by
  intro h_integral_hyp_2 hprim ε K hε hK z r c d n hd hz hr hc h
  have key := hK (z ^ d) r (-(c * (n.factorial : ℤ))) (by rw [← h]; ring) (pow_ne_zero _ hz) hr
    (neg_ne_zero.mpr (mul_ne_zero hc (by exact_mod_cast n.factorial_ne_zero)))
  have h_diff_hyp_86 : |(z : ℝ)| ^ d ≤ ((max |z ^ d| (max |r| |-(c * (n.factorial : ℤ))|) : ℤ) : ℝ) := by
    rw [← abs_pow]
    exact_mod_cast le_max_left _ _
  have log_height_abs_le_lem := (Nat.cast_le (α := ℝ)).mpr (core_arithmetic_le_lem_6232 h_integral_hyp_2 hprim hd hz hr hc h)
  push_cast [Nat.cast_natAbs, Int.cast_abs] at log_height_abs_le_lem
  refine core_arithmetic_le_lem_2140 hε (pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hz)) _) ?_
    (Nat.cast_nonneg _) (log_height_abs_le_lem.trans_eq (by ring)) (h_diff_hyp_86.trans key)
  exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hr

end Corollaries
