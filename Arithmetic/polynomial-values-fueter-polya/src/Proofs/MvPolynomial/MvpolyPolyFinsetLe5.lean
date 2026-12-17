module
public import Proofs.MvPolynomial.MvpolyPolyFinsetLe6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518.AuxNs1208
open MvPolynomial
open scoped Polynomial

theorem aux_sym_55 {f H G : aux_sym_3199} {cs : ℚ} {C0 aux_sym_2246 a κ c1 e1 aux_sym_8790 aux_sym_4323 aux_sym_3415 N B : ℝ}
    (aux_sym_9176 : 1 ≤ C0) (hκ : 0 < κ) (h_step_21035 : κ < a / 2) (hc1 : 1 ≤ c1) (he1 : 0 < e1) (aux_sym_2752 : 0 ≤ aux_sym_2246)
    (hcs : cs ≠ 0) (h_step_19795 : 0 < aux_sym_4323) (h_step_50725 : aux_sym_8790 ≤ a / 2) (h_step_1192 : aux_sym_8790 ≤ 1 / (2 * (a + κ)))
    (h_step_33058 : aux_sym_8790 ≤ 1 / 2)
    (h_step_24630 : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * aux_decl_53 z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i *
        (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|)
    (aux_sym_9572 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)|)
    (aux_sym_10464 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)|)
    (h_step_35657 : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[2] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
      (T.card : ℝ) ≤ aux_sym_2246 * (1 + (N / L) ^ (1 / 2 : ℝ)))
    (hfv : pderiv 1 f = C cs * G)
    (hW : ∀ Y : ℝ, aux_sym_3415 ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
      (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ aux_sym_4323 * Y ^ (1 / 6 : ℝ)) →
      (∀ i, aux_sym_8790 * Y ≤ (z i).1 ∧ aux_sym_8790 * (z i).1 ≤ Y ∧ aux_sym_8790 * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧
        aux_sym_8790 * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
      ∃ i, Y ^ (9 / 4 : ℝ) < |(val G (z i) : ℝ)|)
    (hN : 1 ≤ N) (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, (|(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤
        κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧ c1 < z.2) ∧
      val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧ B ≤ z.2 ∧ z.2 ≤ 2 * B) :
    (T.card : ℝ) ≤ aux_sym_2246 * (1 + (1 / e1) ^ (1 / 2 : ℝ)) *
      (2 * (a + κ) * max (max aux_sym_3415 1)
          ((C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)|) ^ 8) +
        2 * (2 * (a + κ) / aux_sym_4323 + 1) *
          (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (10 / 11 : ℝ)) *
      N ^ (10 / 11 : ℝ) := by
  classical
  set aux_sym_3208 := C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)| with hKG
  set h_step_20660 := max (max aux_sym_3415 1) (aux_sym_3208 ^ 8) with h_step_13429
  set auxDef_8242 := 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) with h_step_2991
  set aux_sym_9700 := aux_sym_2246 * (1 + (1 / e1) ^ (1 / 2 : ℝ)) with hKf
  have ha : 0 < a := by linarith
  have hB0 : 0 ≤ B := by linarith
  have aux_sym_6804 : 0 ≤ N := by linarith
  set Y := B ^ (2 / 3 : ℝ) with h_step_47949
  have h_step_40752 : 1 ≤ Y := Real.one_le_rpow hB (by norm_num)
  have h_step_33655 : 0 < Y := by linarith
  have aux_sym_2192 : B = Y ^ (3 / 2 : ℝ) := by rw [h_step_47949, ← Real.rpow_mul hB0]; norm_num
  have h_step_49671 : Y ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (2 / 3 : ℝ) ≤ 1)
  clear_value aux_sym_3208 h_step_20660 auxDef_8242 aux_sym_9700 Y
  have aux_sym_2202 : ∀ z ∈ T, a / 2 * Y ≤ z.1 ∧ (z.1 : ℝ) ≤ 2 * (a + κ) * Y := fun z hz =>
    aux_le_lem_9991 hκ h_step_21035 h_step_40752 (hT z hz).1.1 (by rw [← aux_sym_2192]; exact (hT z hz).2.2.2.1)
      (by rw [← aux_sym_2192]; exact (hT z hz).2.2.2.2)
  have aux_sym_7333 : 0 ≤ 2 * (a + κ) * Y := by positivity
  have hU : ((T.image Prod.fst).card : ℝ) ≤ 2 * (a + κ) * Y := by
    apply card_le_of_finset_lem_76 _ _ aux_sym_7333
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    have h := aux_sym_2202 z hz
    refine ⟨?_, h.2⟩
    have h0 : (0 : ℝ) < z.1 := lt_of_lt_of_le (by positivity) h.1
    have h_step_51736 : (0 : ℤ) < z.1 := by exact_mod_cast h0
    omega
  have h_step_23817 : ∀ u₀, ((T.filter (fun z => z.1 = u₀)).card : ℝ) ≤
      aux_sym_2246 * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) := fun u₀ =>
    le_of_finset_lem_104 hκ h_step_21035 he1 hB aux_sym_6804 h_step_35657 aux_sym_10464 T
      (fun z hz => ⟨(hT z hz).1.1, (hT z hz).1.2, (hT z hz).2.2.1, (hT z hz).2.2.2.1⟩) u₀
  have h_step_25190 := card_le_of_finset_lem_67 T _ h_step_23817
  have h_step_16496 : 0 ≤ aux_sym_9700 := by rw [hKf]; positivity
  have h_step_23260 : 0 ≤ auxDef_8242 := by rw [h_step_2991]; positivity
  have h_step_16365 : 1 ≤ N ^ (10 / 11 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have h_step_18304 : 1 ≤ h_step_20660 := by rw [h_step_13429]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hS0 : 0 ≤ 2 * (2 * (a + κ) / aux_sym_4323 + 1) * (auxDef_8242 / e1) ^ (10 / 11 : ℝ) := by positivity
  by_cases hA : Y ^ (11 / 10 : ℝ) ≤ N
  · have h_step_11863 : Y ≤ N ^ (10 / 11 : ℝ) := by
      calc Y = (Y ^ (11 / 10 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul h_step_33655.le]; norm_num
        _ ≤ N ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) hA (by norm_num)
    have hsq : (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ) = (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B := by
      rw [show N / (e1 * B ^ 2) = (1 / e1) * N / B ^ 2 by field_simp,
        Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) aux_sym_6804]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
    have h_step_54931 : N ^ (1 / 2 : ℝ) ≤ N ^ (10 / 11 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hYB' : Y / B ≤ 1 := div_le_one_of_le₀ h_step_49671 hB0
    rw [hsq] at h_step_25190
    calc (T.card : ℝ) ≤ _ := h_step_25190
      _ ≤ (2 * (a + κ) * Y) * (aux_sym_2246 * (1 + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B)) := by
          gcongr
      _ = 2 * (a + κ) * aux_sym_2246 * (Y + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * (Y / B)) := by ring
      _ ≤ 2 * (a + κ) * aux_sym_2246 *
          (N ^ (10 / 11 : ℝ) + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (10 / 11 : ℝ) * 1) := by
          gcongr
      _ = 2 * (a + κ) * aux_sym_9700 * N ^ (10 / 11 : ℝ) := by rw [hKf]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith only [mul_le_mul_of_nonneg_left h_step_18304 (by positivity : 0 ≤ 2 * (a + κ) * aux_sym_9700),
            mul_nonneg h_step_16496 hS0]
  · rw [not_le] at hA
    have hNB : N ≤ B ^ 2 := by
      have h1 : Y ^ (11 / 10 : ℝ) ≤ Y ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h_step_40752 (by norm_num)
      rw [← aux_sym_2192] at h1
      linarith only [hA, h1, mul_le_mul_of_nonneg_left hB hB0]
    have hq : N / (e1 * B ^ 2) ≤ 1 / e1 := by
      rw [div_le_div_iff₀ (by positivity) he1]
      linarith only [mul_le_mul_of_nonneg_right hNB he1.le]
    have hq' := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h_step_48102 : aux_sym_2246 * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) ≤ aux_sym_9700 := by
      rw [hKf]
      exact mul_le_mul_of_nonneg_left (by linarith) aux_sym_2752
    have h_step_26779 : (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * aux_sym_9700 :=
      h_step_25190.trans (mul_le_mul_of_nonneg_left h_step_48102 (Nat.cast_nonneg _))
    by_cases h_step_34892 : h_step_20660 ≤ Y
    · rcases T.eq_empty_or_nonempty with h_step_39840 | ⟨z0, h_step_18726⟩
      · rw [h_step_39840, Finset.card_empty, Nat.cast_zero]
        have h0 : 0 ≤ 2 * (a + κ) * h_step_20660 := mul_nonneg (by positivity) (by linarith only [h_step_18304])
        exact mul_nonneg (mul_nonneg h_step_16496 (by linarith only [h0, hS0])) (by positivity)
      have hz := hT z0 h_step_18726
      have hlb := aux_le_lem_3546 hκ h_step_21035 hc1 h_step_24630 aux_sym_9572 z0 hz.1.1 hz.1.2 hz.2.1
      rw [← h_step_2991] at hlb
      have h_step_33705 : Y ^ (19 / 20 : ℝ) ≤ auxDef_8242 / e1 * N := by
        have h1 : Y ^ (19 / 20 : ℝ) = B ^ (19 / 30 : ℝ) := by
          rw [h_step_47949, ← Real.rpow_mul hB0]; norm_num
        have h2 : B ^ (19 / 30 : ℝ) ≤ (z0.2 : ℝ) ^ (19 / 30 : ℝ) :=
          Real.rpow_le_rpow hB0 hz.2.2.2.1 (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left hz.2.2.1 h_step_23260
        rw [h1, div_mul_eq_mul_div, le_div_iff₀ he1]
        linarith only [mul_le_mul_of_nonneg_left h2 he1.le, hlb, h3]
      have h_step_54307 : Y ^ (5 / 6 : ℝ) ≤ (auxDef_8242 / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ) := by
        calc Y ^ (5 / 6 : ℝ) ≤ Y ^ (19 / 22 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h_step_40752 (by norm_num)
          _ = (Y ^ (19 / 20 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul h_step_33655.le]; norm_num
          _ ≤ (auxDef_8242 / e1 * N) ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) h_step_33705 (by norm_num)
          _ = _ := Real.mul_rpow (by positivity) aux_sym_6804
      have h_step_29129 : aux_sym_3415 ≤ Y := by
        have : aux_sym_3415 ≤ h_step_20660 := by rw [h_step_13429]; exact le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have h_step_17321 : aux_sym_3208 ^ 8 ≤ Y := by
        have : aux_sym_3208 ^ 8 ≤ h_step_20660 := by rw [h_step_13429]; exact le_max_right _ _
        linarith
      have hWp : 0 < aux_sym_4323 * Y ^ (1 / 6 : ℝ) := by positivity
      have aux_sym_903 : ∀ z ∈ T, aux_sym_8790 * Y ≤ z.1 ∧ aux_sym_8790 * z.1 ≤ Y ∧ aux_sym_8790 * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧
          aux_sym_8790 * z.2 ≤ Y ^ (3 / 2 : ℝ) := by
        intro z hz
        obtain ⟨hu1, hu2⟩ := aux_sym_2202 z hz
        have hv1 := (hT z hz).2.2.2.1
        have aux_sym_3543 := (hT z hz).2.2.2.2
        rw [← aux_sym_2192]
        have hu0 : 0 ≤ (z.1 : ℝ) := le_trans (by positivity) hu1
        have aux_sym_10642 : 0 ≤ (z.2 : ℝ) := by linarith only [hv1, hB0]
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith only [mul_le_mul_of_nonneg_right h_step_50725 h_step_33655.le, hu1]
        · have h1 := mul_le_mul_of_nonneg_right h_step_1192 hu0
          have h2 : 1 / (2 * (a + κ)) * (z.1 : ℝ) ≤ Y := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith only [hu2]
          linarith only [h1, h2]
        · linarith only [mul_le_mul_of_nonneg_right h_step_33058 hB0, hB0, hv1]
        · linarith only [mul_le_mul_of_nonneg_right h_step_33058 aux_sym_10642, aux_sym_3543]
      have h_step_46199 := card_le_of_finset_lem_54 T
        (fun z => aux_sym_8790 * Y ≤ z.1 ∧ aux_sym_8790 * z.1 ≤ Y ∧
          aux_sym_8790 * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧ aux_sym_8790 * z.2 ≤ Y ^ (3 / 2 : ℝ))
        (fun z => Y ^ (9 / 4 : ℝ) < |(val G z : ℝ)|) (2 * (a + κ) * Y)
        (aux_sym_4323 * Y ^ (1 / 6 : ℝ)) hWp aux_sym_7333
        (fun z hz => ⟨le_trans (by positivity) (aux_sym_2202 z hz).1, (aux_sym_2202 z hz).2⟩)
        (fun z hz => ⟨aux_sym_903 z hz, not_lt.2 (le_of_mvpoly_lem_143 hcs aux_sym_9176 hκ h_step_21035 h_step_40752 hfv h_step_24630 z (hT z hz).1.1
          (hT z hz).2.1 (hT z hz).2.2.1 (by rw [← aux_sym_2192]; exact (hT z hz).2.2.2.1)
          (by rw [← aux_sym_2192]; exact (hT z hz).2.2.2.2) hA.le (by rw [← hKG]; exact h_step_17321))⟩)
        (hW Y h_step_29129)
      have h_step_43739 : Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ) = Y := by rw [← Real.rpow_add h_step_33655]; norm_num
      have aux_sym_2075 : 2 * (a + κ) * Y / (aux_sym_4323 * Y ^ (1 / 6 : ℝ)) =
          2 * (a + κ) / aux_sym_4323 * Y ^ (5 / 6 : ℝ) := by
        rw [div_eq_iff hWp.ne']
        calc 2 * (a + κ) * Y = 2 * (a + κ) * (Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ)) := by rw [h_step_43739]
          _ = _ := by field_simp
      have h_step_1224 : 1 ≤ Y ^ (5 / 6 : ℝ) := Real.one_le_rpow h_step_40752 (by norm_num)
      rw [aux_sym_2075] at h_step_46199
      have h_step_45713 : ((T.image Prod.fst).card : ℝ) ≤ 2 * (2 * (a + κ) / aux_sym_4323 + 1) * Y ^ (5 / 6 : ℝ) := by
        linarith only [h_step_46199, h_step_1224]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * aux_sym_9700 := h_step_26779
        _ ≤ (2 * (2 * (a + κ) / aux_sym_4323 + 1) * Y ^ (5 / 6 : ℝ)) * aux_sym_9700 := by gcongr
        _ ≤ (2 * (2 * (a + κ) / aux_sym_4323 + 1) *
            ((auxDef_8242 / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ))) * aux_sym_9700 := by
            gcongr
        _ = aux_sym_9700 * (2 * (2 * (a + κ) / aux_sym_4323 + 1) * (auxDef_8242 / e1) ^ (10 / 11 : ℝ)) *
            N ^ (10 / 11 : ℝ) := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith only [mul_nonneg h_step_16496 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (a + κ))
              (by linarith only [h_step_18304] : (0 : ℝ) ≤ h_step_20660))]
    · rw [not_le] at h_step_34892
      have h1 : 2 * (a + κ) * h_step_20660 * aux_sym_9700 ≤
          aux_sym_9700 * (2 * (a + κ) * h_step_20660 + 2 * (2 * (a + κ) / aux_sym_4323 + 1) * (auxDef_8242 / e1) ^ (10 / 11 : ℝ)) := by
        linarith only [mul_nonneg h_step_16496 hS0]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * aux_sym_9700 := h_step_26779
        _ ≤ 2 * (a + κ) * Y * aux_sym_9700 := by gcongr
        _ ≤ 2 * (a + κ) * h_step_20660 * aux_sym_9700 := by gcongr
        _ ≤ _ := h1.trans (le_mul_of_one_le_right (by positivity) h_step_16365)

end aux_sym_5167.AuxNs288.AuxNs4518.AuxNs1208
