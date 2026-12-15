import Proofs.PolynomialRings.WittSubspaceNs82WittSubspace336

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open Arithmetic2.WittSubspaceNs70

private theorem core_arithmetic_le_lem_5538 {T q s u r l K' h o A N : ℝ} (hT : 8 ≤ T) (hq : 3 ≤ q) (hs : 0 ≤ s)
    (hu : 1 ≤ u)
    (hr : r = 6 * q * u) (hl : l = 6 * u * (q + 1) * (s + 1)) (hK : 4 * q ≤ K') (hh : 0 < h)
    (ho : 0 ≤ o)
    (h_le_hyp_10100 : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h) (hA : A ≤ q * h + o)
    (hN : N ≤ (q - 2 - 1 / u) * h) :
    (K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o)
        - T * ((r - 1) * l - (s + 1) * r) / r * (q * h - A + o) + h ≤
      T * (l - (2 * s + 1)) * (K' * (h - o) + (1 - 2 / r) * A - N - o) := by
  have hu0 : 0 < u := by linarith
  replace hK : 12 ≤ K' := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have norm_le_lem_480 : 2 ≤ r := by rw [hr]; nlinarith
  have h4 : 4 ≤ u * (q + 1) := by nlinarith
  have h_step_hyp_54532 : 24 * (s + 1) ≤ l := by
    rw [hl]; nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ s + 1)]
  have val_fld_2864 : 0 ≤ T := by linarith
  set G := T * (l - (2 * s + 1)) with hG
  have h_ne_zero_hyp_1506 : 0 ≤ G := mul_nonneg val_fld_2864 (by linarith)
  set c := T * s + T * (l - 4 * s - 2) / r with hc
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg val_fld_2864 hs)
      (div_nonneg (mul_nonneg val_fld_2864 (by linarith)) hr0.le)
  have hA' : c * A ≤ c * (q * h + o) := mul_le_mul_of_nonneg_left hA hc0
  have hN' : G * N ≤ G * ((q - 2 - 1 / u) * h) := mul_le_mul_of_nonneg_left hN h_ne_zero_hyp_1506
  have h3 : G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o =
      G * (2 + 2 / (3 * u)) * h - 2 * G * o / r := by
    rw [hr]; field_simp; ring
  have h5 : G * (2 / (3 * u)) = T * (4 * (q + 1) * (s + 1)) - T * (2 * (2 * s + 1)) / (3 * u) := by
    rw [hG, hl]; field_simp; ring
  have core_arithmetic_eq_lem_23628 : T * (2 * (2 * s + 1)) / (3 * u) ≤ T * (2 * (2 * s + 1)) / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h7 : 13 * T ≤ G * (2 + 2 / (3 * u)) - 2 * T * (l + s) := by
    have e : G * (2 + 2 / (3 * u)) = 2 * G + G * (2 / (3 * u)) := by ring
    rw [e, h5, hG]
    nlinarith [mul_nonneg (mul_nonneg val_fld_2864 (by linarith : (0:ℝ) ≤ q - 3))
        (by linarith : (0:ℝ) ≤ s + 1),
      mul_nonneg val_fld_2864 hs]
  have h_dvd_hyp_98 : 13 * T * h ≤ (G * (2 + 2 / (3 * u)) - 2 * T * (l + s)) * h :=
    mul_le_mul_of_nonneg_right h7 hh.le
  have h_eq_hyp_32 : 2 * G * o / r ≤ G * o := by
    rw [div_le_iff₀ hr0]; nlinarith [mul_nonneg h_ne_zero_hyp_1506 ho]
  have h_step_hyp_48100 : 2 * T * (l + s) * o ≤ 3 * G * o := by
    apply mul_le_mul_of_nonneg_right _ ho; rw [hG]; nlinarith
  have h_step_hyp_13094 : 12 * G * o ≤ K' * G * o := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK h_ne_zero_hyp_1506) ho
  have e : G * (K' * (h - o) + (1 - 2 / r) * A - N - o) -
      ((K' * G + 2 * T * (l + s)) * (h + o)
        - (T * (l - (s + 1)) - T * l / r) * (q * h - A + o) + h) =
      (c * (q * h + o) - c * A) + (G * ((q - 2 - 1 / u) * h) - G * N) +
      (G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o) - 2 * K' * G * o
        - 2 * T * (l + s) * (h + o) - h := by
    rw [hc, hG]; ring
  have hgr : T * ((r - 1) * l - (s + 1) * r) / r = T * (l - (s + 1)) - T * l / r := by
    field_simp; ring
  rw [hgr]
  rw [h3] at e
  have h_eq_hyp_1070 : 8 * h ≤ T * h := mul_le_mul_of_nonneg_right hT hh.le
  linarith

private theorem core_arithmetic_le_lem_5774 {K D g q h o A : ℝ} (hg : 0 ≤ g)
    (h_step_hyp_21130 : g * (q * h + o) ≤ K * (h + o))
    (hD : 0 ≤ D) (h_le_hyp_1424 : 0 ≤ h + o) (h_ne_zero_hyp_1368 : 0 ≤ A) :
    0 ≤ (K + D) * (h + o) - g * (q * h - A + o) := by
  have h1 : g * (q * h - A + o) ≤ g * (q * h + o) := mul_le_mul_of_nonneg_left (by linarith) hg
  nlinarith [mul_nonneg hD h_le_hyp_1424]

private theorem core_arithmetic_le_lem_3468 {q r : ℕ} {h o A J : ℝ} (w : CoreArithmeticNs2806 r → ℝ) (hq : 2 ≤ q)
    (hr : 0 < r)
    (matrix_eq_zero_lem_168 : 0 < J) (ho : 0 ≤ o) : wittSubspaceDef_260 q r (wittSubspaceDef_794 q r h o A J w) = (h + o) / J := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have e1 : wittSubspaceDef_794 q r h o A J w CoreArithmeticNs2806.coreArithmeticDef_472 = (h + o) / J := by simp [wittSubspaceDef_794]
  have e2 : wittSubspaceDef_794 q r h o A J w CoreArithmeticNs2806.mvpolyPolyDerivDef = (h + o) / J := by simp [wittSubspaceDef_794]
  have matrix_linear_eq_lem_9940 : wittSubspaceDef_794 q r h o A J w CoreArithmeticNs2806.beta = (q * h - A + o) / (r * J) := by simp [wittSubspaceDef_794]
  have matrix_linear_eq_lem_662 : wittSubspaceDef_794 q r h o A J w CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem = (A + o) / J := by simp [wittSubspaceDef_794]
  have hb : ((r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J) / q ≤ (h + o) / J := by
    rw [show (r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J = (q * h + 2 * o) / J by
      field_simp; ring]
    rw [div_div, div_le_div_iff₀ (by positivity) matrix_eq_zero_lem_168]
    nlinarith [mul_nonneg ho matrix_eq_zero_lem_168.le]
  rw [wittSubspaceDef_260, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, max_eq_left hb, max_self]

theorem core_arithmetic_lt_lem_654 : IsWittSubspaceLePred152 := by
  intro d q t s m κ h o A N w hd hq hh ho h_le_hyp_10100 h_ne_zero_hyp_1368 hA hN
  have hr0 : 0 < wittSubspaceDef_336 q t := by unfold wittSubspaceDef_336; positivity
  have norm_le_lem_480 : 2 ≤ wittSubspaceDef_336 q t := by unfold wittSubspaceDef_336; nlinarith
  have h_le_hyp_9492 : 6 * (s + 1) ≤ wittSubspaceDef_312 s q t := by
    have : 6 * 1 * 1 * (s + 1) ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega
    unfold wittSubspaceDef_312; omega
  have polynomial_rings_eq_lem_5442 : 2 * s + 1 ≤ wittSubspaceDef_312 s q t := by omega
  have h_sum_eq_hyp_28 : (s + 1) * wittSubspaceDef_336 q t ≤ (wittSubspaceDef_336 q t - 1) * wittSubspaceDef_312 s q t := by
    calc (s + 1) * wittSubspaceDef_336 q t ≤ wittSubspaceDef_312 s q t := by
          unfold wittSubspaceDef_336 wittSubspaceDef_312
          calc (s + 1) * (6 * q * (t + 1)) = 6 * (t + 1) * q * (s + 1) := by ring
            _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr; omega
      _ ≤ (wittSubspaceDef_336 q t - 1) * wittSubspaceDef_312 s q t := Nat.le_mul_of_pos_left _ (by omega)
  have hP : 4 * q ≤ wittSubspaceDef_242 q m := by unfold wittSubspaceDef_242; nlinarith
  have hk : 10 * (2 * wittSubspaceDef_242 q m + 9 * d * q) ≤ matrixLinearDef_290 s m κ d q t := by
    have h_diff_hyp_96 : 1 ≤ d * q := by nlinarith
    have h1 : 100 * d * q * wittSubspaceDef_242 q m ≤ matrixLinearDef_290 s m κ d q t := by
      unfold matrixLinearDef_290 IsCardLePred44
      calc 100 * d * q * wittSubspaceDef_242 q m = 100 * d * q * 1 * (wittSubspaceDef_242 q m + 0 + 0 + 0) := by ring
        _ ≤ _ := by gcongr <;> first | exact Nat.one_le_pow _ _ hr0 | exact Nat.zero_le _
    nlinarith [Nat.mul_le_mul h_diff_hyp_96 (show 12 ≤ wittSubspaceDef_242 q m by omega)]
  set l := wittSubspaceDef_312 s q t with hl
  set T : ℝ := (MatrixLinearNs1090 m : ℝ) with hT
  set K' : ℝ := (wittSubspaceDef_242 q m : ℝ) with hK'
  have h_eq_hyp_7790 : 8 ≤ T := by rw [hT, MatrixLinearNs1090]; push_cast; nlinarith
                                     [sq_nonneg (m : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hrR : (wittSubspaceDef_336 q t : ℝ) = 6 * q * ((t : ℝ) + 1) := by rw [wittSubspaceDef_336]; push_cast; ring
  have h_eq_hyp_6198 : (l : ℝ) = 6 * ((t : ℝ) + 1) * (q + 1) * (s + 1) := by
    rw [hl, wittSubspaceDef_312]; push_cast; ring
  have hG : (wittSubspaceDef_852 s l m : ℝ) = T * (l - (2 * s + 1)) := by
    rw [wittSubspaceDef_852, Nat.cast_mul, Nat.cast_sub polynomial_rings_eq_lem_5442]; push_cast; ring
  have hg : (wittSubspaceDef_568 (wittSubspaceDef_336 q t) s l m : ℝ) =
      T * ((wittSubspaceDef_336 q t - 1) * l - (s + 1) * wittSubspaceDef_336 q t) := by
    rw [wittSubspaceDef_568, Nat.cast_mul, Nat.cast_sub h_sum_eq_hyp_28, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ wittSubspaceDef_336 q t)]
    push_cast; ring
  have hK : (wittSubspaceDef_772 q s l m : ℝ) = K' * (T * (l - (2 * s + 1))) := by rw [wittSubspaceDef_772, Nat.cast_mul, hG]
  have hD : (IsCoeffNatDegTotDegLePred s l m : ℝ) = 2 * T * (l + s) := by rw [IsCoeffNatDegTotDegLePred]; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < wittSubspaceDef_336 q t := by exact_mod_cast hr0
  have matrix_eq_zero_lem_168 : 0 < wittSubspaceDef_702 d q m h := by unfold wittSubspaceDef_702; positivity
  have hW := core_arithmetic_le_lem_3468 (h := h) (A := A) w (by omega : 2 ≤ q) hr0 matrix_eq_zero_lem_168 ho
  have hS : absDef_528 d q (wittSubspaceDef_336 q t) s l m κ
      (wittSubspaceDef_794 q (wittSubspaceDef_336 q t) h o A (wittSubspaceDef_702 d q m h) w) 0 =
      d / wittSubspaceDef_702 d q m h * ((wittSubspaceDef_772 q s l m + IsCoeffNatDegTotDegLePred s l m) * (h + o)
        - wittSubspaceDef_568 (wittSubspaceDef_336 q t) s l m / (wittSubspaceDef_336 q t : ℝ) * (q * h - A + o)) := by
    rw [absDef_528, hW]; simp only [wittSubspaceDef_794]; simp
    field_simp
  have h_lt_hyp_74 : (l : ℝ) ≤ 4 * (l - (2 * s + 1)) := by
    have : ((6 * (s + 1) : ℕ) : ℝ) ≤ l := by exact_mod_cast h_le_hyp_9492
    push_cast at this; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have val_fld_2864 : (0 : ℝ) ≤ T := by linarith
  have h_ne_zero_hyp_1506 : 0 ≤ T * ((l : ℝ) - (2 * s + 1)) := mul_nonneg val_fld_2864 (by linarith)
  have hP' : 4 * (q : ℝ) ≤ K' := by rw [hK']; exact_mod_cast hP
  have hgl : (wittSubspaceDef_568 (wittSubspaceDef_336 q t) s l m : ℝ) / wittSubspaceDef_336 q t ≤ T * l := by
    rw [div_le_iff₀ hr']
    have : wittSubspaceDef_568 (wittSubspaceDef_336 q t) s l m ≤ MatrixLinearNs1090 m * (l * wittSubspaceDef_336 q t) := by
      unfold wittSubspaceDef_568
      exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
          (by rw [Nat.mul_comm l]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    have : (wittSubspaceDef_568 (wittSubspaceDef_336 q t) s l m : ℝ) ≤ MatrixLinearNs1090 m * (l * wittSubspaceDef_336 q t) := by exact_mod_cast this
    rw [hT]; linarith
  have h_le_hyp_8568 : 0 ≤ (q : ℝ) * h + o := by positivity
  have hX : 0 ≤ ((wittSubspaceDef_772 q s l m : ℝ) + IsCoeffNatDegTotDegLePred s l m) * (h + o)
      - wittSubspaceDef_568 (wittSubspaceDef_336 q t) s l m / (wittSubspaceDef_336 q t : ℝ) * (q * h - A + o) := by
    apply core_arithmetic_le_lem_5774 (by positivity) _ (by positivity) (by positivity) h_ne_zero_hyp_1368
    rw [hK]
    have e1 := mul_le_mul_of_nonneg_right hgl h_le_hyp_8568
    have e2 := mul_le_mul_of_nonneg_right h_lt_hyp_74 val_fld_2864
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right hP' (mul_nonneg h_ne_zero_hyp_1506 hh.le)
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ K' by linarith) (mul_nonneg h_ne_zero_hyp_1506 ho)
    have matrix_linear_eq_lem_8308 := mul_le_mul_of_nonneg_right e2 h_le_hyp_8568
    linarith only [e1, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308]
  refine ⟨by rw [hS]; exact mul_nonneg (by positivity) hX, ?_⟩
  have h_le_hyp_14672 : (10 * (2 * K' + 9 * d * q) : ℝ) ≤ matrixLinearDef_290 s m κ d q t := by
    rw [hK']; exact_mod_cast hk
  have h_eq_hyp_4966 : 1 / (matrixLinearDef_290 s m κ d q t : ℝ) ≤ d / wittSubspaceDef_702 d q m h * h := by
    rw [show (d : ℝ) / wittSubspaceDef_702 d q m h * h = 1 / (10 * (2 * K' + 9 * d * q)) by
      unfold wittSubspaceDef_702; rw [hK']; field_simp]
    exact one_div_le_one_div_of_le (by positivity) h_le_hyp_14672
  have h_step_hyp_20220 : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h := by
    rw [hK] at h_le_hyp_10100; linarith only [h_le_hyp_10100, mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) ho]
  have key := core_arithmetic_le_lem_5538 (u := (t : ℝ) + 1) h_eq_hyp_7790 hq' hs0
      (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    hrR h_eq_hyp_6198 hP' hh ho h_step_hyp_20220 hA hN
  have h_le_hyp_3272 : 0 ≤ (d : ℝ) / wittSubspaceDef_702 d q m h := by positivity
  have artin_galois_eq_lem_4406 := mul_le_mul_of_nonneg_left key h_le_hyp_3272
  rw [hS, hK, hD, hG, hg]
  calc _ ≤ (d : ℝ) / wittSubspaceDef_702 d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((wittSubspaceDef_336 q t - 1) * l - (s + 1) * wittSubspaceDef_336 q t) / wittSubspaceDef_336 q t * (q * h - A + o)) +
          d / wittSubspaceDef_702 d q m h * h := by gcongr
    _ = (d : ℝ) / wittSubspaceDef_702 d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((wittSubspaceDef_336 q t - 1) * l - (s + 1) * wittSubspaceDef_336 q t) / wittSubspaceDef_336 q t *
              (q * h - A + o) + h) := by ring
    _ ≤ _ := artin_galois_eq_lem_4406
    _ = _ := by ring

end Arithmetic2.WittSubspaceNs82
