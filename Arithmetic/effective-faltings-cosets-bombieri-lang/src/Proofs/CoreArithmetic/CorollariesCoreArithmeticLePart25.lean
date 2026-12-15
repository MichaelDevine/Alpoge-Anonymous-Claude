module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

public section

namespace Corollaries

open AbcStatement

private theorem core_arithmetic_le_lem_5648 (h : IsPolynomialRingsNeZeroPred26) (x y : ℤ) :
    coreArithmeticDef_1038 (x * y) ≤ coreArithmeticDef_1038 x * coreArithmeticDef_1038 y := by
  unfold coreArithmeticDef_1038
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem core_arithmetic_le_lem_5694 (h : IsPolynomialRingsNeZeroPred26) {x y : ℤ} (hxy : x ∣ y) (hy : y ≠ 0) :
    coreArithmeticDef_1038 x ≤ coreArithmeticDef_1038 y :=
  h.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hxy) (Int.natAbs_ne_zero.mpr hy)

private theorem core_arithmetic_le_lem_6290 (h : IsPolynomialRingsNeZeroPred26) {x : ℤ} (hx : x ≠ 0) : coreArithmeticDef_1038 x ≤ x.natAbs :=
  h.2.2.1 _ (Int.natAbs_pos.mpr hx)

private theorem core_arithmetic_le_lem_6716 (h : IsPolynomialRingsNeZeroPred26) {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    coreArithmeticDef_1038 ((a : ℤ) ^ n) ≤ a := by
  unfold coreArithmeticDef_1038
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (h.2.2.1 1 one_pos).trans ha
  · rw [h.2.1 _ _ hn]
    exact h.2.2.1 _ ha

private theorem core_arithmetic_dvd_lem_14 {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

theorem core_arithmetic_eq_lem_19520 : IsPolynomialRingsLtPred42 := by
  intro h_integral_hyp_2 ε K hε hK a b n ha hb hsum
  set c : ℤ := -((a : ℤ) ^ n + b)
  set g : ℕ := Int.gcd ((a : ℤ) ^ n) b
  have deriv_coeff_nat_deg_le_lem_6 : (a : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : a ≠ 0))
  have hc : c ≠ 0 := neg_ne_zero.mpr hsum
  have key := hK ((a : ℤ) ^ n) b c (by ring) deriv_coeff_nat_deg_le_lem_6 hb hc
  have hga : (g : ℤ) ∣ (a : ℤ) ^ n := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right _ _
  have matrix_linear_mem_lem_2216 : (g : ℤ) ∣ c := (dvd_add hga hgb).neg_right
  have h_le_hyp_272 : g ≤ b.natAbs := Nat.gcd_le_right _ (Int.natAbs_pos.mpr hb)
  have hR : coreArithmeticDef_1038 ((a : ℤ) ^ n / g * (b / g) * (c / g)) ≤
      a * b.natAbs * coreArithmeticDef_1038 ((a : ℤ) ^ n + b) := by
    refine (core_arithmetic_le_lem_5648 h_integral_hyp_2 _ _).trans (Nat.mul_le_mul ((core_arithmetic_le_lem_5648 h_integral_hyp_2 _ _).trans
      (Nat.mul_le_mul ?_ ?_)) ?_)
    · exact (core_arithmetic_le_lem_5694 h_integral_hyp_2 (core_arithmetic_dvd_lem_14 hga) deriv_coeff_nat_deg_le_lem_6).trans (core_arithmetic_le_lem_6716 h_integral_hyp_2 (by omega) n)
    · refine (core_arithmetic_le_lem_6290 h_integral_hyp_2 ?_).trans
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr (core_arithmetic_dvd_lem_14 hgb)))
      exact fun h0 ↦ hb (by rw [← Int.ediv_mul_cancel hgb, h0, zero_mul])
    · refine (core_arithmetic_le_lem_5694 h_integral_hyp_2 (core_arithmetic_dvd_lem_14 matrix_linear_mem_lem_2216) hc).trans_eq ?_
      simp only [coreArithmeticDef_1038, c, Int.natAbs_neg]
  have h_step_hyp_29220 : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by simp
  have hmax : (a : ℝ) ^ n ≤ ((max |(a : ℤ) ^ n| (max |b| |c|) : ℤ) : ℝ) := by
    have h : (a : ℤ) ^ n ≤ max |(a : ℤ) ^ n| (max |b| |c|) := le_max_of_le_left (le_abs_self _)
    exact_mod_cast h
  have hg' : (g : ℝ) ≤ |(b : ℝ)| := by rw [← h_step_hyp_29220]; exact_mod_cast h_le_hyp_272
  have hR' : (coreArithmeticDef_1038 ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ≤
      (a : ℝ) * |(b : ℝ)| * coreArithmeticDef_1038 ((a : ℤ) ^ n + b) := by
    rw [← h_step_hyp_29220]; exact_mod_cast hR
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < K := by
    by_contra hK0
    have : K * g * (coreArithmeticDef_1038 ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hK0)
        (Nat.cast_nonneg _)) (by positivity)
    have : (0 : ℝ) < a ^ n := by positivity
    linarith
  refine hmax.trans (key.trans ?_)
  gcongr

end Corollaries
