module
public import Proofs.PolynomialRings.PolynomialRingsNs378CombinatoricsGraphLe

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues.PolynomialRingsNs378
open MvPolynomial
open scoped Polynomial

theorem core_arithmetic_prop_of_matrix_lem {f H G : BinaryPolynomial} {cs : ℚ} {C0 ArtinGaloisNs674 a κ c1 e1 primeSpectrumIdealPrimeSpectrumDef_10 mvpolyPolyDef_574 IsPolynomialRingsExistsPred146 N B : ℝ}
    (val_fld_5594 : 1 ≤ C0) (hκ : 0 < κ) (h_step_hyp_23748 : κ < a / 2) (hc1 : 1 ≤ c1) (he1 : 0 < e1) (val_fld_1540 : 0 ≤ ArtinGaloisNs674)
    (hcs : cs ≠ 0) (h_step_hyp_22396 : 0 < mvpolyPolyDef_574) (h_le_hyp_14026 : primeSpectrumIdealPrimeSpectrumDef_10 ≤ a / 2) (h_le_hyp_336 : primeSpectrumIdealPrimeSpectrumDef_10 ≤ 1 / (2 * (a + κ)))
    (h_le_hyp_9272 : primeSpectrumIdealPrimeSpectrumDef_10 ≤ 1 / 2)
    (h_card_hyp_78 : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * matrix_linear_le_lem_4 z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i *
        (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|)
    (val_fld_5822 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)|)
    (val_fld_6406 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)|)
    (h_le_hyp_9992 : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[2] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
      (T.card : ℝ) ≤ ArtinGaloisNs674 * (1 + (N / L) ^ (1 / 2 : ℝ)))
    (hfv : pderiv 1 f = C cs * G)
    (hW : ∀ Y : ℝ, IsPolynomialRingsExistsPred146 ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
      (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ mvpolyPolyDef_574 * Y ^ (1 / 6 : ℝ)) →
      (∀ i, primeSpectrumIdealPrimeSpectrumDef_10 * Y ≤ (z i).1 ∧ primeSpectrumIdealPrimeSpectrumDef_10 * (z i).1 ≤ Y ∧ primeSpectrumIdealPrimeSpectrumDef_10 * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧
        primeSpectrumIdealPrimeSpectrumDef_10 * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
      ∃ i, Y ^ (9 / 4 : ℝ) < |(val G (z i) : ℝ)|)
    (hN : 1 ≤ N) (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, (|(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤
        κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧ c1 < z.2) ∧
      val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧ B ≤ z.2 ∧ z.2 ≤ 2 * B) :
    (T.card : ℝ) ≤ ArtinGaloisNs674 * (1 + (1 / e1) ^ (1 / 2 : ℝ)) *
      (2 * (a + κ) * max (max IsPolynomialRingsExistsPred146 1)
          ((C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)|) ^ 8) +
        2 * (2 * (a + κ) / mvpolyPolyDef_574 + 1) *
          (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (10 / 11 : ℝ)) *
      N ^ (10 / 11 : ℝ) := by
  classical
  set IdealClosedMatrixStruct := C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)| with hKG
  set h_eq_hyp_3646 := max (max IsPolynomialRingsExistsPred146 1) (IdealClosedMatrixStruct ^ 8) with h_step_hyp_15202
  set IsAbsIffPred30 := 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) with h_le_hyp_832
  set MvpolyPolyStruct378 := ArtinGaloisNs674 * (1 + (1 / e1) ^ (1 / 2 : ℝ)) with hKf
  have ha : 0 < a := by linarith
  have hB0 : 0 ≤ B := by linarith
  have val_fld_4070 : 0 ≤ N := by linarith
  set Y := B ^ (2 / 3 : ℝ) with h_step_hyp_54166
  have h_le_hyp_11368 : 1 ≤ Y := Real.one_le_rpow hB (by norm_num)
  have h_mem_hyp_2608 : 0 < Y := by linarith
  have val_fld_1154 : B = Y ^ (3 / 2 : ℝ) := by rw [h_step_hyp_54166, ← Real.rpow_mul hB0]; norm_num
  have h_step_hyp_56102 : Y ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (2 / 3 : ℝ) ≤ 1)
  clear_value IdealClosedMatrixStruct h_eq_hyp_3646 IsAbsIffPred30 MvpolyPolyStruct378 Y
  have matrix_linear_exists_lem_288 : ∀ z ∈ T, a / 2 * Y ≤ z.1 ∧ (z.1 : ℝ) ≤ 2 * (a + κ) * Y := fun z hz =>
    polynomial_rings_le_of_abs_lem_16 hκ h_step_hyp_23748 h_le_hyp_11368 (hT z hz).1.1 (by rw [← val_fld_1154]; exact (hT z hz).2.2.2.1)
      (by rw [← val_fld_1154]; exact (hT z hz).2.2.2.2)
  have prop_fld_1538 : 0 ≤ 2 * (a + κ) * Y := by positivity
  have hU : ((T.image Prod.fst).card : ℝ) ≤ 2 * (a + κ) * Y := by
    apply card_le_lem_1174 _ _ prop_fld_1538
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    have h := matrix_linear_exists_lem_288 z hz
    refine ⟨?_, h.2⟩
    have h0 : (0 : ℝ) < z.1 := lt_of_lt_of_le (by positivity) h.1
    have h_deriv_hyp_28 : (0 : ℤ) < z.1 := by exact_mod_cast h0
    omega
  have h_step_hyp_26934 : ∀ u₀, ((T.filter (fun z => z.1 = u₀)).card : ℝ) ≤
      ArtinGaloisNs674 * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) := fun u₀ =>
    ideal_norm_ideal_le_of_prime_spectrum_lem_52 hκ h_step_hyp_23748 he1 hB val_fld_4070 h_le_hyp_9992 val_fld_6406 T
      (fun z hz => ⟨(hT z hz).1.1, (hT z hz).1.2, (hT z hz).2.2.1, (hT z hz).2.2.2.1⟩) u₀
  have h_le_hyp_7034 := card_le_lem_1094 T _ h_step_hyp_26934
  have h_le_hyp_4542 : 0 ≤ MvpolyPolyStruct378 := by rw [hKf]; positivity
  have h_le_hyp_6484 : 0 ≤ IsAbsIffPred30 := by rw [h_le_hyp_832]; positivity
  have h_lt_hyp_628 : 1 ≤ N ^ (10 / 11 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have h_le_hyp_5090 : 1 ≤ h_eq_hyp_3646 := by rw [h_step_hyp_15202]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hS0 : 0 ≤ 2 * (2 * (a + κ) / mvpolyPolyDef_574 + 1) * (IsAbsIffPred30 / e1) ^ (10 / 11 : ℝ) := by positivity
  by_cases hA : Y ^ (11 / 10 : ℝ) ≤ N
  · have h_eq_zero_hyp_34 : Y ≤ N ^ (10 / 11 : ℝ) := by
      calc Y = (Y ^ (11 / 10 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul h_mem_hyp_2608.le]; norm_num
        _ ≤ N ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) hA (by norm_num)
    have hsq : (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ) = (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B := by
      rw [show N / (e1 * B ^ 2) = (1 / e1) * N / B ^ 2 by field_simp,
        Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) val_fld_4070]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
    have h_step_hyp_62054 : N ^ (1 / 2 : ℝ) ≤ N ^ (10 / 11 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hYB' : Y / B ≤ 1 := div_le_one_of_le₀ h_step_hyp_56102 hB0
    rw [hsq] at h_le_hyp_7034
    calc (T.card : ℝ) ≤ _ := h_le_hyp_7034
      _ ≤ (2 * (a + κ) * Y) * (ArtinGaloisNs674 * (1 + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B)) := by
          gcongr
      _ = 2 * (a + κ) * ArtinGaloisNs674 * (Y + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * (Y / B)) := by ring
      _ ≤ 2 * (a + κ) * ArtinGaloisNs674 *
          (N ^ (10 / 11 : ℝ) + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (10 / 11 : ℝ) * 1) := by
          gcongr
      _ = 2 * (a + κ) * MvpolyPolyStruct378 * N ^ (10 / 11 : ℝ) := by rw [hKf]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith only [mul_le_mul_of_nonneg_left h_le_hyp_5090 (by positivity : 0 ≤ 2 * (a + κ) * MvpolyPolyStruct378),
            mul_nonneg h_le_hyp_4542 hS0]
  · rw [not_le] at hA
    have hNB : N ≤ B ^ 2 := by
      have h1 : Y ^ (11 / 10 : ℝ) ≤ Y ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h_le_hyp_11368 (by norm_num)
      rw [← val_fld_1154] at h1
      linarith only [hA, h1, mul_le_mul_of_nonneg_left hB hB0]
    have hq : N / (e1 * B ^ 2) ≤ 1 / e1 := by
      rw [div_le_div_iff₀ (by positivity) he1]
      linarith only [mul_le_mul_of_nonneg_right hNB he1.le]
    have hq' := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h_step_hyp_54324 : ArtinGaloisNs674 * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) ≤ MvpolyPolyStruct378 := by
      rw [hKf]
      exact mul_le_mul_of_nonneg_left (by linarith) val_fld_1540
    have h_le_hyp_7490 : (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * MvpolyPolyStruct378 :=
      h_le_hyp_7034.trans (mul_le_mul_of_nonneg_left h_step_hyp_54324 (Nat.cast_nonneg _))
    by_cases h_eq_hyp_6070 : h_eq_hyp_3646 ≤ Y
    · rcases T.eq_empty_or_nonempty with h_step_hyp_45116 | ⟨z0, h_step_hyp_21172⟩
      · rw [h_step_hyp_45116, Finset.card_empty, Nat.cast_zero]
        have h0 : 0 ≤ 2 * (a + κ) * h_eq_hyp_3646 := mul_nonneg (by positivity) (by linarith only [h_le_hyp_5090])
        exact mul_nonneg (mul_nonneg h_le_hyp_4542 (by linarith only [h0, hS0])) (by positivity)
      have hz := hT z0 h_step_hyp_21172
      have hlb := log_height_le_of_finrank_lem_4 hκ h_step_hyp_23748 hc1 h_card_hyp_78 val_fld_5822 z0 hz.1.1 hz.1.2 hz.2.1
      rw [← h_le_hyp_832] at hlb
      have h_step_hyp_38170 : Y ^ (19 / 20 : ℝ) ≤ IsAbsIffPred30 / e1 * N := by
        have h1 : Y ^ (19 / 20 : ℝ) = B ^ (19 / 30 : ℝ) := by
          rw [h_step_hyp_54166, ← Real.rpow_mul hB0]; norm_num
        have h2 : B ^ (19 / 30 : ℝ) ≤ (z0.2 : ℝ) ^ (19 / 30 : ℝ) :=
          Real.rpow_le_rpow hB0 hz.2.2.2.1 (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left hz.2.2.1 h_le_hyp_6484
        rw [h1, div_mul_eq_mul_div, le_div_iff₀ he1]
        linarith only [mul_le_mul_of_nonneg_left h2 he1.le, hlb, h3]
      have h_step_hyp_61380 : Y ^ (5 / 6 : ℝ) ≤ (IsAbsIffPred30 / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ) := by
        calc Y ^ (5 / 6 : ℝ) ≤ Y ^ (19 / 22 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h_le_hyp_11368 (by norm_num)
          _ = (Y ^ (19 / 20 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul h_mem_hyp_2608.le]; norm_num
          _ ≤ (IsAbsIffPred30 / e1 * N) ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) h_step_hyp_38170 (by norm_num)
          _ = _ := Real.mul_rpow (by positivity) val_fld_4070
      have h_le_hyp_8114 : IsPolynomialRingsExistsPred146 ≤ Y := by
        have : IsPolynomialRingsExistsPred146 ≤ h_eq_hyp_3646 := by rw [h_step_hyp_15202]; exact le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have h_le_hyp_4792 : IdealClosedMatrixStruct ^ 8 ≤ Y := by
        have : IdealClosedMatrixStruct ^ 8 ≤ h_eq_hyp_3646 := by rw [h_step_hyp_15202]; exact le_max_right _ _
        linarith
      have hWp : 0 < mvpolyPolyDef_574 * Y ^ (1 / 6 : ℝ) := by positivity
      have prod_prop_lem : ∀ z ∈ T, primeSpectrumIdealPrimeSpectrumDef_10 * Y ≤ z.1 ∧ primeSpectrumIdealPrimeSpectrumDef_10 * z.1 ≤ Y ∧ primeSpectrumIdealPrimeSpectrumDef_10 * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧
          primeSpectrumIdealPrimeSpectrumDef_10 * z.2 ≤ Y ^ (3 / 2 : ℝ) := by
        intro z hz
        obtain ⟨hu1, hu2⟩ := matrix_linear_exists_lem_288 z hz
        have hv1 := (hT z hz).2.2.2.1
        have matrix_linear_eq_lem_4296 := (hT z hz).2.2.2.2
        rw [← val_fld_1154]
        have hu0 : 0 ≤ (z.1 : ℝ) := le_trans (by positivity) hu1
        have abs_sum_le_lem_246 : 0 ≤ (z.2 : ℝ) := by linarith only [hv1, hB0]
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith only [mul_le_mul_of_nonneg_right h_le_hyp_14026 h_mem_hyp_2608.le, hu1]
        · have h1 := mul_le_mul_of_nonneg_right h_le_hyp_336 hu0
          have h2 : 1 / (2 * (a + κ)) * (z.1 : ℝ) ≤ Y := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith only [hu2]
          linarith only [h1, h2]
        · linarith only [mul_le_mul_of_nonneg_right h_le_hyp_9272 hB0, hB0, hv1]
        · linarith only [mul_le_mul_of_nonneg_right h_le_hyp_9272 abs_sum_le_lem_246, matrix_linear_eq_lem_4296]
      have h_eq_hyp_8038 := card_le_of_inj_lem_8 T
        (fun z => primeSpectrumIdealPrimeSpectrumDef_10 * Y ≤ z.1 ∧ primeSpectrumIdealPrimeSpectrumDef_10 * z.1 ≤ Y ∧
          primeSpectrumIdealPrimeSpectrumDef_10 * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧ primeSpectrumIdealPrimeSpectrumDef_10 * z.2 ≤ Y ^ (3 / 2 : ℝ))
        (fun z => Y ^ (9 / 4 : ℝ) < |(val G z : ℝ)|) (2 * (a + κ) * Y)
        (mvpolyPolyDef_574 * Y ^ (1 / 6 : ℝ)) hWp prop_fld_1538
        (fun z hz => ⟨le_trans (by positivity) (matrix_linear_exists_lem_288 z hz).1, (matrix_linear_exists_lem_288 z hz).2⟩)
        (fun z hz => ⟨prod_prop_lem z hz, not_lt.2 (polynomial_rings_prop_of_deriv_abs_lem hcs val_fld_5594 hκ h_step_hyp_23748 h_le_hyp_11368 hfv h_card_hyp_78 z (hT z hz).1.1
          (hT z hz).2.1 (hT z hz).2.2.1 (by rw [← val_fld_1154]; exact (hT z hz).2.2.2.1)
          (by rw [← val_fld_1154]; exact (hT z hz).2.2.2.2) hA.le (by rw [← hKG]; exact h_le_hyp_4792))⟩)
        (hW Y h_le_hyp_8114)
      have h_step_hyp_49408 : Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ) = Y := by rw [← Real.rpow_add h_mem_hyp_2608]; norm_num
      have log_height_le_lem_26 : 2 * (a + κ) * Y / (mvpolyPolyDef_574 * Y ^ (1 / 6 : ℝ)) =
          2 * (a + κ) / mvpolyPolyDef_574 * Y ^ (5 / 6 : ℝ) := by
        rw [div_eq_iff hWp.ne']
        calc 2 * (a + κ) * Y = 2 * (a + κ) * (Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ)) := by rw [h_step_hyp_49408]
          _ = _ := by field_simp
      have h_le_hyp_344 : 1 ≤ Y ^ (5 / 6 : ℝ) := Real.one_le_rpow h_le_hyp_11368 (by norm_num)
      rw [log_height_le_lem_26] at h_eq_hyp_8038
      have h_step_hyp_51620 : ((T.image Prod.fst).card : ℝ) ≤ 2 * (2 * (a + κ) / mvpolyPolyDef_574 + 1) * Y ^ (5 / 6 : ℝ) := by
        linarith only [h_eq_hyp_8038, h_le_hyp_344]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * MvpolyPolyStruct378 := h_le_hyp_7490
        _ ≤ (2 * (2 * (a + κ) / mvpolyPolyDef_574 + 1) * Y ^ (5 / 6 : ℝ)) * MvpolyPolyStruct378 := by gcongr
        _ ≤ (2 * (2 * (a + κ) / mvpolyPolyDef_574 + 1) *
            ((IsAbsIffPred30 / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ))) * MvpolyPolyStruct378 := by
            gcongr
        _ = MvpolyPolyStruct378 * (2 * (2 * (a + κ) / mvpolyPolyDef_574 + 1) * (IsAbsIffPred30 / e1) ^ (10 / 11 : ℝ)) *
            N ^ (10 / 11 : ℝ) := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith only [mul_nonneg h_le_hyp_4542 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (a + κ))
              (by linarith only [h_le_hyp_5090] : (0 : ℝ) ≤ h_eq_hyp_3646))]
    · rw [not_le] at h_eq_hyp_6070
      have h1 : 2 * (a + κ) * h_eq_hyp_3646 * MvpolyPolyStruct378 ≤
          MvpolyPolyStruct378 * (2 * (a + κ) * h_eq_hyp_3646 + 2 * (2 * (a + κ) / mvpolyPolyDef_574 + 1) * (IsAbsIffPred30 / e1) ^ (10 / 11 : ℝ)) := by
        linarith only [mul_nonneg h_le_hyp_4542 hS0]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * MvpolyPolyStruct378 := h_le_hyp_7490
        _ ≤ 2 * (a + κ) * Y * MvpolyPolyStruct378 := by gcongr
        _ ≤ 2 * (a + κ) * h_eq_hyp_3646 * MvpolyPolyStruct378 := by gcongr
        _ ≤ _ := h1.trans (le_mul_of_one_le_right (by positivity) h_lt_hyp_628)

end Arithmetic2.Deduction.BinaryValues.PolynomialRingsNs378
