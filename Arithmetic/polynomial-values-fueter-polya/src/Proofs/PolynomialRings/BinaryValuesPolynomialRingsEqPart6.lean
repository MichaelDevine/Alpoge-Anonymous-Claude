module
public import Proofs.PolynomialRings.PolynomialRingsNs378CoreArithmeticMatrix

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

theorem polynomial_rings_eq_lem_4356 : IsPolynomialRingsEqPred1314 := by
  intro h_step_hyp_44430 h_step_hyp_13630 hSub val_fld_256 core_arithmetic_le_lem_4802 h_step_hyp_43736 f a htop ha hm
  obtain ⟨H, C0, hH, val_fld_5594, h_card_hyp_78⟩ := h_step_hyp_44430 f (1 / 60) (by norm_num)
  obtain ⟨κ, c1, e1, hκ, h_step_hyp_23748, hc1, he1, h_ne_zero_hyp_248⟩ := val_fld_256 f (2 / 3) 4 a htop (by norm_num) ha
  obtain ⟨cs, r, g, hcs, hr, hg, hfv⟩ := core_arithmetic_le_lem_4802 f a htop ha hm
  obtain ⟨ArtinGaloisNs674, val_fld_1540⟩ := hSub 2 (by norm_num)
  rw [hm] at h_ne_zero_hyp_248
  have h_step_hyp_50370 : ((2 / 3 : ℚ) : ℝ) = 2 / 3 := by norm_num
  have h_finrank_eq_hyp_16 : ((4 : ℚ) : ℝ) - ((2 : ℕ) : ℝ) * (2 / 3 : ℝ) = 8 / 3 := by norm_num
  have h_sum_hyp_146 : ((4 : ℚ) : ℝ) - ((2 : ℕ) : ℝ) = 2 := by norm_num
  simp only [h_step_hyp_50370] at h_ne_zero_hyp_248
  simp only [h_finrank_eq_hyp_16, h_sum_hyp_146] at h_ne_zero_hyp_248
  have val_fld_5822 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)| := fun u v h core_arithmetic_eq_lem_15176 => (h_ne_zero_hyp_248 u v h core_arithmetic_eq_lem_15176).1
  have val_fld_6406 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)| := fun u v h core_arithmetic_eq_lem_15176 => (h_ne_zero_hyp_248 u v h core_arithmetic_eq_lem_15176).2
  simp only [Nat.cast_ofNat] at val_fld_1540
  have h_le_hyp_11126 : 0 ≤ ArtinGaloisNs674 := by
    have h := val_fld_1540 0 1 0 1 0 ∅ one_pos le_rfl (fun t ht => absurd (ht.1.trans ht.2) (by norm_num))
      (by simp)
    rw [zero_div, Real.zero_rpow (by norm_num), add_zero, mul_one] at h
    simpa using h
  have hmem : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsMatrixLinearExistsPred266 (2 / 3) a κ c1 ↔
      (|(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧ c1 < z.2) := by
    intro z
    simp only [IsMatrixLinearExistsPred266, Set.mem_ofPred_eq, Rat.cast_intCast, h_step_hyp_50370]
  set primeSpectrumIdealPrimeSpectrumDef_10 : ℝ := min (min (a / 2) (1 / (2 * (a + κ)))) (1 / 2)
  have h_lt_hyp_1902 : 0 < primeSpectrumIdealPrimeSpectrumDef_10 := lt_min (lt_min (by linarith) (by positivity)) (by norm_num)
  obtain ⟨mvpolyPolyDef_574, IsPolynomialRingsExistsPred146, h_step_hyp_22396, hW⟩ := h_step_hyp_43736 g r primeSpectrumIdealPrimeSpectrumDef_10 hr h_lt_hyp_1902 hg
  obtain ⟨Cb, h_step_hyp_9860⟩ : ∃ Cb : ℝ, ∀ N B : ℝ, 1 ≤ N → 1 ≤ B → ∀ T : Finset (ℤ × ℤ),
      (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsMatrixLinearExistsPred266 (2 / 3) a κ c1 ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧
        B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) → (T.card : ℝ) ≤ Cb * N ^ (10 / 11 : ℝ) :=
    ⟨_, fun N B hN hB T hT => PolynomialRingsNs378.core_arithmetic_prop_of_matrix_lem val_fld_5594 hκ h_step_hyp_23748 hc1 he1 h_le_hyp_11126 hcs h_step_hyp_22396
      (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (min_le_left _ _) (min_le_right _ _))
      (min_le_right _ _) h_card_hyp_78 val_fld_5822 val_fld_6406 val_fld_1540 hfv hW hN hB T
      (fun z hz => ⟨(hmem z).1 (hT z hz).1, (hT z hz).2⟩)⟩
  obtain ⟨LinearRecurrenceNs138, hCs⟩ : ∃ LinearRecurrenceNs138 : ℝ, ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsMatrixLinearExistsPred266 (2 / 3) a κ c1 →
      val H z ≠ 0 → (z.2 : ℝ) ≤ LinearRecurrenceNs138 * (1 + |(val f z : ℝ)|) ^ (2 : ℝ) := by
    refine ⟨(4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (30 / 19 : ℝ), fun z hz h_step_hyp_24646 => ?_⟩
    rw [hmem] at hz
    have hlb := PolynomialRingsNs378.log_height_le_of_finrank_lem_4 hκ h_step_hyp_23748 hc1 h_card_hyp_78 val_fld_5822 z hz.1 hz.2 h_step_hyp_24646
    have abs_sum_le_lem_246 : (0 : ℝ) < z.2 := by linarith [hz.2]
    have hf1 : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
    have h_le_hyp_6484 : 0 ≤ 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) := by positivity
    have hb : (z.2 : ℝ) ^ (19 / 30 : ℝ) ≤
        4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1 * (1 + |(val f z : ℝ)|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he1]
      linarith only [hlb, h_le_hyp_6484]
    calc (z.2 : ℝ) = ((z.2 : ℝ) ^ (19 / 30 : ℝ)) ^ (30 / 19 : ℝ) := by
          rw [← Real.rpow_mul abs_sum_le_lem_246.le]; norm_num
      _ ≤ (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1 * (1 + |(val f z : ℝ)|)) ^ (30 / 19 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hb (by norm_num)
      _ = (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (30 / 19 : ℝ) *
          (1 + |(val f z : ℝ)|) ^ (30 / 19 : ℝ) := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
  refine ⟨κ, c1, hκ, by linarith, ?_⟩
  apply h_step_hyp_13630 f H _ (1 / 11) (max LinearRecurrenceNs138 Cb) 2 hH (by norm_num)
  · intro z hz
    have h2 : c1 < ((z.2 : ℚ) : ℝ) := hz.2
    have h3 : (1 : ℝ) < ((z.2 : ℚ) : ℝ) := by linarith
    exact_mod_cast h3.le
  · intro z hz h_step_hyp_24646
    exact (hCs z hz h_step_hyp_24646).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro N B hN hB T hT
    rw [show (1 : ℝ) - 1 / 11 = 10 / 11 by norm_num]
    exact (h_step_hyp_9860 N B hN hB T hT).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Arithmetic2.Deduction.BinaryValues
