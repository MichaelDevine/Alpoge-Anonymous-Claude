module
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeNeZero

public section

namespace Corollaries.ConvexMeasureNs782

open AbcStatement Finset

private theorem coprime_lt_lem_8 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : wittSubspaceDef_222 A B ≠ 0) :
    0 < (IsConvexMeasureLtPred52 A B).1 ∧ 0 < (IsConvexMeasureLtPred52 A B).2 ∧
      (IsConvexMeasureLtPred52 A B).1.Coprime (IsConvexMeasureLtPred52 A B).2 := by
  have h_lt_hyp_1018 : 0 < convexMeasureDef_674 A B :=
    Nat.gcd_pos_of_pos_left _ (by have := Int.natAbs_pos.mpr hA; positivity)
  have hu : ((convexMeasureDef_674 A B : ℕ) : ℤ) ∣ 4 * A ^ 3 := Int.ofNat_dvd_left.mpr (by
    simpa [convexMeasureDef_674, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _)
  have core_arithmetic_eq_lem_15176 : ((convexMeasureDef_674 A B : ℕ) : ℤ) ∣ 27 * B ^ 2 := Int.ofNat_dvd_left.mpr (by
    simpa [convexMeasureDef_674, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _)
  have hu' : convexMeasureDef_626 A B * convexMeasureDef_674 A B = 4 * A ^ 3 := Int.ediv_mul_cancel hu
  have hv' : convexMeasureDef_720 A B * convexMeasureDef_674 A B = 27 * B ^ 2 := Int.ediv_mul_cancel core_arithmetic_eq_lem_15176
  have hw' : convexMeasureDef_356 A B * convexMeasureDef_674 A B = wittSubspaceDef_222 A B := by
    rw [convexMeasureDef_356, add_mul, hu', hv', wittSubspaceDef_222]
  have hu0 : convexMeasureDef_626 A B ≠ 0 := fun h ↦ hA (by simpa [h] using hu'.symm)
  have abs_sum_le_lem_246 : convexMeasureDef_720 A B ≠ 0 := fun h ↦ hB (by simpa [h] using hv'.symm)
  have hw0 : convexMeasureDef_356 A B ≠ 0 := fun h ↦ hD (by simpa [h] using hw'.symm)
  have hua : (convexMeasureDef_626 A B).natAbs = 4 * A.natAbs ^ 3 / convexMeasureDef_674 A B := by
    refine (Nat.div_eq_of_eq_mul_left h_lt_hyp_1018 ?_).symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (congrArg Int.natAbs hu').symm
  have hva : (convexMeasureDef_720 A B).natAbs = 27 * B.natAbs ^ 2 / convexMeasureDef_674 A B := by
    refine (Nat.div_eq_of_eq_mul_left h_lt_hyp_1018 ?_).symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (congrArg Int.natAbs hv').symm
  have huv : IsCoprime (convexMeasureDef_626 A B) (convexMeasureDef_720 A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, hua, hva]
    exact Nat.coprime_div_gcd_div_gcd h_lt_hyp_1018
  obtain ⟨x, y, hxy⟩ := huv
  have hwu : IsCoprime (convexMeasureDef_356 A B) (convexMeasureDef_626 A B) :=
    ⟨y, x - y, by rw [convexMeasureDef_356]; linear_combination hxy⟩
  have hvw : IsCoprime (convexMeasureDef_720 A B) (convexMeasureDef_356 A B) :=
    ⟨y - x, x, by rw [convexMeasureDef_356]; linear_combination hxy⟩
  have hcop : ∀ {m k : ℤ}, IsCoprime m k → m.natAbs.Coprime k.natAbs :=
    fun h ↦ Int.isCoprime_iff_gcd_eq_one.mp h
  unfold IsConvexMeasureLtPred52
  split_ifs
  · exact ⟨Int.natAbs_pos.mpr hu0, Int.natAbs_pos.mpr abs_sum_le_lem_246, hcop ⟨x, y, hxy⟩⟩
  · exact ⟨Int.natAbs_pos.mpr hw0, Int.natAbs_pos.mpr hu0, hcop hwu⟩
  · exact ⟨Int.natAbs_pos.mpr abs_sum_le_lem_246, Int.natAbs_pos.mpr hw0, hcop hvw⟩

private theorem exp_le_lem_430 (m : ℕ) : 1 ≤ naturalRadical m :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem core_arithmetic_le_lem_5282 (A B : ℤ) : 1 ≤ IsProdLePred18 A B :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private theorem core_arithmetic_le_lem_4198 {c H : ℝ} (hc : 0 < c) (hH : 1 ≤ H) (h_le_hyp_11060 : c ≤ 31 * H) :
    c * H ^ (-(1 : ℝ) / 6) ≤ 31 * c ^ ((5 : ℝ) / 6) := by
  have h_ne_zero_hyp_280 : 0 < H := one_pos.trans_le hH
  have hsplit : c = c ^ ((5 : ℝ) / 6) * c ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add hc]; norm_num
  have h31 : (31 : ℝ) ^ ((1 : ℝ) / 6) ≤ 31 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have h_step_hyp_53056 : c ^ ((1 : ℝ) / 6) ≤ 31 * H ^ ((1 : ℝ) / 6) :=
    calc c ^ ((1 : ℝ) / 6) ≤ (31 * H) ^ ((1 : ℝ) / 6) := by gcongr
      _ = 31 ^ ((1 : ℝ) / 6) * H ^ ((1 : ℝ) / 6) := Real.mul_rpow (by norm_num) h_ne_zero_hyp_280.le
      _ ≤ 31 * H ^ ((1 : ℝ) / 6) := by gcongr
  have h_mem_hyp_3154 : H ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add h_ne_zero_hyp_280]; norm_num
  calc c * H ^ (-(1 : ℝ) / 6)
      = c ^ ((5 : ℝ) / 6) * (c ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6)) := by
        rw [← mul_assoc, ← hsplit]
    _ ≤ c ^ ((5 : ℝ) / 6) * (31 * H ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6)) := by gcongr
    _ = 31 * c ^ ((5 : ℝ) / 6) := by rw [mul_assoc, h_mem_hyp_3154]; ring

private theorem core_arithmetic_le_lem_6562 (hPR : IsCoreArithmeticNeZeroPred20) {K : ℕ → ℕ} (hK : IsCoprimeLePred8 K)
    {X Z : ℝ} (hX : 1 ≤ X) (IsConvexMeasureExistsPred82 : 1 ≤ Z) {A B : ℤ} (h : IsConvexMeasureNeZeroPred6 X Z A B) :
    (IsProdLePred18 A B : ℝ) ≤ abelianHeightsDef_430 * convexMeasureDef_796 K * X ^ 9 := by
  obtain ⟨h_step_hyp_26672, hA, hB, hD, hN, hH⟩ := h
  obtain ⟨ha, hb, hab⟩ := coprime_lt_lem_8 hA hB hD
  obtain ⟨h1, h2⟩ := hPR A B h_step_hyp_26672 hA hB hD
  set a := (IsConvexMeasureLtPred52 A B).1
  set b := (IsConvexMeasureLtPred52 A B).2
  set c : ℝ := ((a + b : ℕ) : ℝ) with h_step_hyp_13634
  set R : ℝ := (abelianHeightsDef_430 : ℝ)
  have hR : 1 ≤ R := by simp [R, abelianHeightsDef_430]
  have h_le_hyp_1782 : 1 ≤ (artin_galois_eq_lem_3504 A B : ℝ) := IsConvexMeasureExistsPred82.trans hH
  have hr : 1 ≤ (naturalRadical (a * b * (a + b)) : ℝ) := by exact_mod_cast exp_le_lem_430 _
  have hs : 1 ≤ (IsProdLePred18 A B : ℝ) := by exact_mod_cast core_arithmetic_le_lem_5282 A B
  have hc : 0 < c := by rw [h_step_hyp_13634]; exact_mod_cast Nat.add_pos_left ha b
  have h_le_hyp_11060 : c ≤ 31 * artin_galois_eq_lem_3504 A B := by rw [h_step_hyp_13634]; exact_mod_cast h2
  have deriv_coeff_nat_deg_le_lem_6 : 0 ≤ (artin_galois_eq_lem_3504 A B : ℝ) ^ (-(1 : ℝ) / 6) := by positivity
  have hrs : (naturalRadical (a * b * (a + b)) : ℝ) * IsProdLePred18 A B ≤
      R * X * (c * (artin_galois_eq_lem_3504 A B : ℝ) ^ (-(1 : ℝ) / 6)) :=
    h1.trans (by rw [← mul_assoc]; gcongr)
  have h_integral_hyp_2 : (naturalRadical (a * b * (a + b)) : ℝ) ≤ 31 * R * X * c ^ ((5 : ℝ) / 6) :=
    calc (naturalRadical (a * b * (a + b)) : ℝ) ≤ (naturalRadical (a * b * (a + b)) : ℝ) * IsProdLePred18 A B :=
          le_mul_of_one_le_right (by positivity) hs
      _ ≤ R * X * (c * (artin_galois_eq_lem_3504 A B : ℝ) ^ (-(1 : ℝ) / 6)) := hrs
      _ ≤ R * X * (31 * c ^ ((5 : ℝ) / 6)) := by
        exact mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_4198 hc h_le_hyp_1782 h_le_hyp_11060) (by positivity)
      _ = 31 * R * X * c ^ ((5 : ℝ) / 6) := by ring
  have hL : 1 ≤ 31 * R * X := by nlinarith
  have h_subset_hyp_160 : c ≤ convexMeasureDef_796 K * X ^ 8 :=
    calc c ≤ (K 34 : ℝ) ^ 7 * (31 * R * X) ^ 8 := hK _ hL a b ha hb hab h_integral_hyp_2
      _ = ((K 34 ^ 7 * (31 * abelianHeightsDef_430) ^ 8 : ℕ) : ℝ) * X ^ 8 := by push_cast [R]; ring
      _ ≤ convexMeasureDef_796 K * X ^ 8 := by
        gcongr; exact_mod_cast le_max_right _ _
  calc (IsProdLePred18 A B : ℝ) ≤ (naturalRadical (a * b * (a + b)) : ℝ) * IsProdLePred18 A B :=
        le_mul_of_one_le_left (by positivity) hr
    _ ≤ R * X * (c * (artin_galois_eq_lem_3504 A B : ℝ) ^ (-(1 : ℝ) / 6)) := hrs
    _ ≤ R * X * (convexMeasureDef_796 K * X ^ 8 * 1) := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos h_le_hyp_1782 (by norm_num)
    _ = R * convexMeasureDef_796 K * X ^ 9 := by ring

private theorem log_le_lem_1600 {P X : ℝ} (hP : 1 ≤ P) (hX : 1 ≤ X) (n : ℕ) :
    1 + Real.log ⌊P * X ^ 9⌋₊ ≤
      (1 + P + 36 * ((n : ℝ) + 1)) * X ^ (1 / (2 * ((n : ℝ) + 1))) := by
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with h_step_hyp_42006
  have hε : 0 < ε := by positivity
  have h_step_hyp_61424 : 0 < X := one_pos.trans_le hX
  have h_le_hyp_15242 : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h_eq_hyp_7576 : 1 ≤ P * X ^ 9 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hX)
  have h_card_eq_hyp_2 : Real.log ⌊P * X ^ 9⌋₊ ≤ Real.log (P * X ^ 9) := by
    rcases Nat.eq_zero_or_pos ⌊P * X ^ 9⌋₊ with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg h_eq_hyp_7576
    · exact Real.log_le_log (by exact_mod_cast h) (Nat.floor_le (by linarith))
  have diff_on_diff_exists_lem_8 : Real.log (P * X ^ 9) = Real.log P + 9 * Real.log X := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have h_log_le_hyp_386 : Real.log X ≤ 2 * ((n : ℝ) + 1) * X ^ ε := by
    have h := Real.log_le_rpow_div h_step_hyp_61424.le hε
    rwa [h_step_hyp_42006, div_div_eq_mul_div, div_one, mul_comm, ← h_step_hyp_42006] at h
  have h_log_le_hyp_12 : Real.log P ≤ P := Real.log_le_self (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_15242 (by linarith : (0 : ℝ) ≤ 1 + P),
    mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (by positivity : (0 : ℝ) ≤ X ^ ε)]

theorem core_arithmetic_eq_lem_3748 : IsCoreArithmeticEqPred1826 := by
  intro hPR K C hK hT n X Z hX IsConvexMeasureExistsPred82 S hS
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with h_step_hyp_42006
  set P : ℝ := (abelianHeightsDef_430 : ℝ) * convexMeasureDef_796 K with h_step_hyp_30688
  set N := ⌊P * X ^ 9⌋₊
  set T : ℝ := (convexMeasureDef_498 K C n : ℝ) * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6) with h_step_hyp_58650
  have hP : 1 ≤ P := by
    refine one_le_mul_of_one_le_of_one_le (by simp [abelianHeightsDef_430]) ?_
    exact_mod_cast one_le_two.trans (le_max_left 2 _)
  have h_step_hyp_61424 : 0 < X := one_pos.trans_le hX
  have hmaps : (S : Set (ℤ × ℤ)).MapsTo (fun q ↦ IsProdLePred18 q.1 q.2) (Icc 1 N) := fun q hq ↦
    Finset.mem_Icc.mpr ⟨core_arithmetic_le_lem_5282 _ _, Nat.le_floor (core_arithmetic_le_lem_6562 hPR hK hX IsConvexMeasureExistsPred82 (hS q hq))⟩
  have h_step_hyp_26934 (s : ℕ) (hs : s ∈ Icc 1 N) :
      ((S.filter (fun q ↦ IsProdLePred18 q.1 q.2 = s)).card : ℝ) ≤ T / s :=
    hT n X Z hX IsConvexMeasureExistsPred82 s (Finset.mem_Icc.mp hs).1 _ fun q hq ↦
      ⟨hS q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  have val_fld_2864 : 0 ≤ T := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h_step_hyp_61424.le _))
    (Real.rpow_nonneg (zero_le_one.trans IsConvexMeasureExistsPred82) _)
  have matrix_linear_eq_lem_5150 : X ^ (1 + 1 / ((n : ℝ) + 1)) = X ^ (1 + ε) * X ^ ε := by
    rw [← Real.rpow_add h_step_hyp_61424, h_step_hyp_42006]; congr 1; field_simp; ring
  calc (S.card : ℝ)
      = ∑ s ∈ Icc 1 N, ((S.filter (fun q ↦ IsProdLePred18 q.1 q.2 = s)).card : ℝ) := by
        rw [card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
    _ ≤ ∑ s ∈ Icc 1 N, T / s := Finset.sum_le_sum h_step_hyp_26934
    _ = T * harmonic N := by
        rw [harmonic_eq_sum_Icc]; push_cast; simp only [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ T * (1 + Real.log N) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) val_fld_2864
    _ ≤ T * ((1 + P + 36 * ((n : ℝ) + 1)) * X ^ ε) :=
        mul_le_mul_of_nonneg_left (log_le_lem_1600 hP hX n) val_fld_2864
    _ = convexMeasureDef_732 K C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
        rw [matrix_linear_eq_lem_5150, convexMeasureDef_732, h_step_hyp_58650, h_step_hyp_30688]; push_cast; ring

end Corollaries.ConvexMeasureNs782
