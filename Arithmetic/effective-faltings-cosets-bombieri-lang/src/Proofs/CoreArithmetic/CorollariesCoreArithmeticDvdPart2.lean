module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

public section

namespace Corollaries

open AbcStatement

private theorem core_arithmetic_dvd_lem_58 {A B C u v w : ℤ}
    (hgcd : Int.gcd (Int.gcd u v) w = 1) (heq : A * u + B * v = C * w) :
    (Int.gcd (A * u) (B * v) : ℤ) ∣ A * B * C := by
  have hu : (Int.gcd (A * u) (B * v) : ℤ) ∣ A * u := Int.gcd_dvd_left _ _
  have core_arithmetic_eq_lem_15176 : (Int.gcd (A * u) (B * v) : ℤ) ∣ B * v := Int.gcd_dvd_right _ _
  have hw : (Int.gcd (A * u) (B * v) : ℤ) ∣ C * w := heq ▸ dvd_add hu core_arithmetic_eq_lem_15176
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  rw [Int.gcd_eq_gcd_ab u v] at hxy
  have h_supp_eq_hyp_22 : A * B * C = A * u * (B * C * x * u.gcdA v) + B * v * (A * C * x * u.gcdB v) +
      C * w * (A * B * y) := by
    linear_combination (-(A * B * C)) * hxy
  rw [h_supp_eq_hyp_22]
  exact dvd_add (dvd_add (hu.mul_right _) (core_arithmetic_eq_lem_15176.mul_right _)) (hw.mul_right _)

private theorem core_arithmetic_le_lem_5648 (h : IsPolynomialRingsNeZeroPred26) (x y : ℤ) :
    coreArithmeticDef_1038 (x * y) ≤ coreArithmeticDef_1038 x * coreArithmeticDef_1038 y := by
  unfold coreArithmeticDef_1038
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem core_arithmetic_dvd_lem_14 {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

private theorem core_arithmetic_le_of_abs_lem_12 (h_step_hyp_31388 : IsPolynomialRingsLePred86) {k : ℕ} (hk : 1 ≤ k) {x : ℤ} {M : ℝ}
    (hx : IsArtinGaloisExistsPred114 k x.natAbs) (hM : |(x : ℝ)| ≤ M) : (coreArithmeticDef_1038 x : ℝ) ≤ M ^ ((1 : ℝ) / k) := by
  have deriv_coeff_nat_deg_le_lem_6 : ((coreArithmeticDef_1038 x : ℝ)) ^ k ≤ M := by
    calc (coreArithmeticDef_1038 x : ℝ) ^ k ≤ (x.natAbs : ℝ) := by exact_mod_cast h_step_hyp_31388 k _ hx
      _ = |(x : ℝ)| := by simp [Nat.cast_natAbs]
      _ ≤ M := hM
  calc (coreArithmeticDef_1038 x : ℝ) = ((coreArithmeticDef_1038 x : ℝ) ^ k) ^ ((1 : ℝ) / k) := by
        rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)]
    _ ≤ M ^ ((1 : ℝ) / k) := by gcongr

theorem core_arithmetic_eq_lem_11108 : IsPolynomialRingsLtPred64 := by
  intro h_integral_hyp_2 h_step_hyp_31388 ε K hε hK A B C u v w p q r hp hq hr h0 hgcd hu core_arithmetic_eq_lem_15176 hw heq
  have core_arithmetic_eq_lem_7230 := h0
  simp only [mul_ne_zero_iff] at core_arithmetic_eq_lem_7230
  obtain ⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hu0⟩, abs_sum_le_lem_246⟩, hw0⟩ := core_arithmetic_eq_lem_7230
  have h_supp_eq_hyp_22 : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have key := hK (A * u) (B * v) (-(C * w)) (by linear_combination heq) (mul_ne_zero hA hu0)
    (mul_ne_zero hB abs_sum_le_lem_246) (neg_ne_zero.mpr (mul_ne_zero hC hw0))
  set g : ℕ := Int.gcd (A * u) (B * v)
  set M : ℝ := max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|) with h_step_hyp_22732
  set X : ℝ := |(A : ℝ) * B * C| with hX
  set S : ℝ := (1 : ℝ) / p + 1 / q + 1 / r with hS
  have hmax : ((max |A * u| (max |B * v| |-(C * w)|) : ℤ) : ℝ) = M := by
    simp [h_step_hyp_22732, abs_neg]
  rw [hmax] at key
  have h_dvd_hyp_96 : (g : ℤ) ∣ A * B * C := core_arithmetic_dvd_lem_58 hgcd heq
  have h_le_hyp_11190 : (g : ℝ) ≤ X := by
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr h_supp_eq_hyp_22) (Int.natAbs_dvd_natAbs.mpr h_dvd_hyp_96)
    rw [Int.natAbs_natCast] at h
    calc (g : ℝ) ≤ ((A * B * C).natAbs : ℝ) := by exact_mod_cast h
      _ = X := by simp [hX, Nat.cast_natAbs]
  have hX1 : 1 ≤ X := by
    have h : (1 : ℤ) ≤ |A * B * C| := Int.one_le_abs h_supp_eq_hyp_22
    simp only [hX]
    exact_mod_cast h
  have h_mem_hyp_1978 : |(u : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs hA
    calc |(u : ℝ)| ≤ |(A : ℝ)| * |(u : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(A : ℝ) * u| := (abs_mul _ _).symm
      _ ≤ M := le_max_left _ _
  have h_eq_hyp_2232 : |(v : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(B : ℝ)| := by exact_mod_cast Int.one_le_abs hB
    calc |(v : ℝ)| ≤ |(B : ℝ)| * |(v : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(B : ℝ) * v| := (abs_mul _ _).symm
      _ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_mem_hyp_3364 : |(w : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(C : ℝ)| := by exact_mod_cast Int.one_le_abs hC
    calc |(w : ℝ)| ≤ |(C : ℝ)| * |(w : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(C : ℝ) * w| := (abs_mul _ _).symm
      _ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have prop_fld_1538 : 0 < M := lt_of_lt_of_le (by simpa using hu0) h_mem_hyp_1978
  have hga : (g : ℤ) ∣ A * u := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ B * v := Int.gcd_dvd_right _ _
  have matrix_linear_mem_lem_2216 : (g : ℤ) ∣ -(C * w) := dvd_neg.mpr (heq ▸ dvd_add hga hgb)
  have h_le_hyp_3060 : coreArithmeticDef_1038 (A * u / g * (B * v / g) * (-(C * w) / g)) ≤
      (A * B * C).natAbs * coreArithmeticDef_1038 u * coreArithmeticDef_1038 v * coreArithmeticDef_1038 w := by
    have hdvd : A * u / g * (B * v / g) * (-(C * w) / g) ∣ A * B * C * u * v * w := by
      rw [show A * B * C * u * v * w = -(A * u * (B * v) * (-(C * w))) by ring, dvd_neg]
      exact mul_dvd_mul (mul_dvd_mul (core_arithmetic_dvd_lem_14 hga) (core_arithmetic_dvd_lem_14 hgb)) (core_arithmetic_dvd_lem_14 matrix_linear_mem_lem_2216)
    calc _ ≤ coreArithmeticDef_1038 (A * B * C * u * v * w) :=
          h_integral_hyp_2.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hdvd) (Int.natAbs_ne_zero.mpr h0)
      _ ≤ coreArithmeticDef_1038 (A * B * C) * coreArithmeticDef_1038 u * coreArithmeticDef_1038 v * coreArithmeticDef_1038 w :=
          (core_arithmetic_le_lem_5648 h_integral_hyp_2 _ _).trans (Nat.mul_le_mul_right _ ((core_arithmetic_le_lem_5648 h_integral_hyp_2 _ _).trans
            (Nat.mul_le_mul_right _ (core_arithmetic_le_lem_5648 h_integral_hyp_2 _ _))))
      _ ≤ (A * B * C).natAbs * coreArithmeticDef_1038 u * coreArithmeticDef_1038 v * coreArithmeticDef_1038 w := by
          gcongr
          exact h_integral_hyp_2.2.2.1 _ (Int.natAbs_pos.mpr h_supp_eq_hyp_22)
  set R : ℝ := (coreArithmeticDef_1038 (A * u / g * (B * v / g) * (-(C * w) / g)) : ℝ) with h_eq_hyp_7114
  have hR : R ≤ X * M ^ S := by
    calc R ≤ ((A * B * C).natAbs : ℝ) * coreArithmeticDef_1038 u * coreArithmeticDef_1038 v * coreArithmeticDef_1038 w := by
          rw [h_eq_hyp_7114]
          exact_mod_cast h_le_hyp_3060
      _ ≤ X * M ^ ((1 : ℝ) / p) * M ^ ((1 : ℝ) / q) * M ^ ((1 : ℝ) / r) := by
          rw [show ((A * B * C).natAbs : ℝ) = X by simp [hX, Nat.cast_natAbs]]
          gcongr
          · exact core_arithmetic_le_of_abs_lem_12 h_step_hyp_31388 hp hu h_mem_hyp_1978
          · exact core_arithmetic_le_of_abs_lem_12 h_step_hyp_31388 hq core_arithmetic_eq_lem_15176 h_eq_hyp_2232
          · exact core_arithmetic_le_of_abs_lem_12 h_step_hyp_31388 hr hw h_mem_hyp_3364
      _ = X * M ^ S := by rw [hS, Real.rpow_add prop_fld_1538, Real.rpow_add prop_fld_1538]; ring
  have hK0 : 0 < K := by
    by_contra h
    have hneg : K * g * R ^ (1 + ε) ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)
    linarith
  have h_step_hyp_29856 : R ^ (1 + ε) ≤ X ^ (1 + ε) * M ^ (S * (1 + ε)) := by
    calc R ^ (1 + ε) ≤ (X * M ^ S) ^ (1 + ε) := by gcongr
      _ = X ^ (1 + ε) * M ^ (S * (1 + ε)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul prop_fld_1538.le]
  have h_step_hyp_39898 : M ≤ K * X ^ (2 + ε) * M ^ ((1 + ε) * S) := by
    calc M ≤ K * g * R ^ (1 + ε) := key
      _ ≤ K * X * (X ^ (1 + ε) * M ^ (S * (1 + ε))) := by gcongr
      _ = K * X ^ (2 + ε) * M ^ ((1 + ε) * S) := by
          rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add (by linarith : 0 < X) 1 (1 + ε),
            Real.rpow_one, mul_comm S]
          ring
  rw [Real.rpow_sub prop_fld_1538, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos prop_fld_1538 _)]
  exact h_step_hyp_39898

end Corollaries
