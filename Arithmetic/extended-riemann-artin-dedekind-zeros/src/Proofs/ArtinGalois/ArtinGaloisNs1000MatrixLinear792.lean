module

public import Proofs.CoreArithmetic.ArtinGaloisNs1000LogLe1046

@[expose] public section

open scoped NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000

open ArtinDedekindLSeries ArtinDedekindLSeries.ArtinGaloisNs38 AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem matrixLinearDef_792 (w₀ : CombinatoricsGraphNs232 L) (ϖ : 𝓞 L) {β₀ : ℝ} (hβ₀ : 0 < β₀) (h_step_hyp_11720 : β₀ ≤ 1 / 100) (C : ℝ)
    {ϑ δ : ℝ} (val_fld_2606 : 0 < ϑ) (hδ : 0 < δ) {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    ∀ W IsMatrixLinearExistsPred280 K₀ : ℝ, 0 ≤ W → W ≤ ((N * n * M : ℕ) : ℝ) * n →
    ((N * n * M * ((core_arithmetic_le_lem_14 n + 1) * 2 ^ combinatoricsGraphDef_260 A x) : ℕ) : ℝ) ≤ 61 * K₀ →
    (2 : ℝ) ^ combinatoricsGraphDef_260 A x / (64 * n) * artinGaloisDef_126 (Fintype.card (L ≃ₐ[ℚ] L)) n * W -
        Fintype.card (L ≃ₐ[ℚ] L) * ((N * n * M : ℕ) : ℝ) * (core_arithmetic_le_lem_14 n + 1) * (4 * n) ≤ IsMatrixLinearExistsPred280 →
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ lq h_le_hyp_48 : ℝ, x ^ 2 ≤ lq → lq ≤ 2 * x ^ 2 → x ^ 2 ≤ h_le_hyp_48 →
    h_le_hyp_48 ≤ lq + sum_iff_lem w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ eL : ℝ, 0 ≤ eL → eL ≤ 1 →
      artinGaloisDef_254 (combinatoricsGraphDef_260 A x) (64 * n) (card_le_lem_296 N n M)
          (logDef_66 (Fintype.card (L ≃ₐ[ℚ] L)) n (card_le_lem_296 N n M)
            (h * W * h_le_hyp_48 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
              (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
            (x ^ c₀) h ν (IsArtinGaloisNePred22 w₀ ϖ) eL) (x ^ c₀) ≤
        h * IsMatrixLinearExistsPred280 * lq + K₀ * h * n ^ 2 *
          (1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + sum_iff_lem w₀ ϖ + |IsArtinGaloisNePred22 w₀ ϖ| + 1) * Real.log n +
            δ * Real.log x) := by
  classical
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := by exact_mod_cast Fintype.card_pos
  have abs_eq_lem_1044 : 0 ≤ sum_iff_lem w₀ ϖ := by
    unfold sum_iff_lem
    have : 0 ≤ Real.log (max (IsArtinGaloisNePred12 w₀ ϖ) 4) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    linarith
  have hc0 : 0 < 32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) := by positivity
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) val_fld_2606).bound hc0)
  refine ⟨max (max x₁ 3) (max (max (Real.exp (1 / ϑ))
    ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) / (128 * (δ / 488))))
    (max ((4 * A + 28) / (δ / 488)) (5 * |IsArtinGaloisNePred22 w₀ ϖ| / (δ / 488)))), ?_⟩
  intro x hx n hn1 hxn h_step_hyp_35640 N M hN hM hPa W IsMatrixLinearExistsPred280 K₀ h_prod_ne_zero_hyp_6 h_le_hyp_9018 hK h_cont_hyp_88 h h_step_hyp_26740 h_poly_hyp_94 lq h_le_hyp_48 h_eq_hyp_3938 h_log_le_hyp_652
    h_step_hyp_33752 h_step_hyp_59534 ν h_lt_hyp_468 h_le_hyp_10708 eL h_le_hyp_442 h_le_hyp_7368
  have hxa := le_trans (le_max_left _ _) hx
  have hxb := le_trans (le_max_right _ _) hx
  have h_le_hyp_10408 : x₁ ≤ x := le_trans (le_max_left _ _) hxa
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hxa
  have hxc := le_trans (le_max_left _ _) hxb
  have hxd := le_trans (le_max_right _ _) hxb
  have hxe : Real.exp (1 / ϑ) ≤ x := le_trans (le_max_left _ _) hxc
  have h_card_le_hyp_330 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) / (128 * (δ / 488)) ≤ x :=
    le_trans (le_max_right _ _) hxc
  have hxA : (4 * A + 28) / (δ / 488) ≤ x := le_trans (le_max_left _ _) hxd
  have h_abs_hyp_146 : 5 * |IsArtinGaloisNePred22 w₀ ϖ| / (δ / 488) ≤ x := le_trans (le_max_right _ _) hxd
  rw [div_le_iff₀ (by positivity)] at h_card_le_hyp_330 hxA h_abs_hyp_146
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h_log_hyp_534 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h_log_le_hyp_392 : 1 / ϑ ≤ Real.log x := by
    rw [← Real.log_exp (1 / ϑ)]; exact Real.log_le_log (Real.exp_pos _) hxe
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by linarith
  have h_card_le_hyp_258 : 1 ≤ Real.log n := by
    have h1 : Real.log (x ^ ϑ) ≤ Real.log n := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hxn
    rw [Real.log_rpow hx0] at h1
    have h2 : ϑ * (1 / ϑ) ≤ ϑ * Real.log x := mul_le_mul_of_nonneg_left h_log_le_hyp_392 val_fld_2606.le
    rw [mul_one_div_cancel val_fld_2606.ne'] at h2
    linarith
  have hlo : 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log x ^ 3 ≤ δ / 488 * n := by
    have h1 := hx₁ x h_le_hyp_10408
    have matrix_linear_eq_lem_9940 : Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log x) 3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _), matrix_linear_eq_lem_9940] at h1
    have h2 : Real.log x ^ 3 ≤ 32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) * n :=
      (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hxn hc0.le))
    calc 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log x ^ 3
        ≤ 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          (32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) * n) := by gcongr
      _ = δ / 488 * n := by field_simp
  have hP1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul hN hn1) hM : 1 * 1 * 1 ≤ N * n * M)
  have h_step_hyp_36616 : ((N * n * M : ℕ) : ℝ) ≤ x ^ c₀ := by
    refine hPa.trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
    linarith [le_abs_self aQ]
  have hxS : x ≤ x ^ c₀ := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ])
  have h_abs_le_hyp_42 : 1024 * x ^ 7 ≤ (2 : ℝ) ^ combinatoricsGraphDef_260 A x := by
    have h1 := core_arithmetic_le_lem_3036 hA hx1
    have h2 : x ^ (7 : ℝ) ≤ x ^ (2 * A + 7) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h3 : x ^ (7 : ℝ) = x ^ (7 : ℕ) := by exact_mod_cast Real.rpow_natCast x 7
    rw [h3] at h2; linarith
  have hg : (combinatoricsGraphDef_260 A x : ℝ) ≤ (4 * A + 25) * x := by
    have h1 := log_le_lem_1620 hA hx1
    have h2 : Real.logb 2 x ≤ 2 * x := by
      rw [Real.logb]
      have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h_step_hyp_15620 : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
      rw [div_le_iff₀ (by linarith)]
      have h4 := mul_lt_mul_of_pos_left polynomial_rings_mem_of_mvpoly_poly_lem_170 (by linarith : (0 : ℝ) < 2 * x)
      linarith only [h4, h_step_hyp_15620]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * A + 7)
    linarith only [h1, h3, hx1]
  have hg0 : (0 : ℝ) ≤ (combinatoricsGraphDef_260 A x : ℝ) := Nat.cast_nonneg _
  have hnp : ((artinGaloisDef_126 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℕ) : ℝ) =
      26 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * n * (50 * n + 1) := by
    have h2 : core_arithmetic_le_lem_14 n * (core_arithmetic_le_lem_14 n + 1) / 2 = 25 * n * (50 * n + 1) := by
      unfold core_arithmetic_le_lem_14; exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
    unfold artinGaloisDef_126; rw [h2]; unfold core_arithmetic_le_lem_14; push_cast; ring
  have h_eq_hyp_4822 : ((card_le_lem_296 N n M : NNReal) : ℝ) = (Real.sqrt ((N * n * M : ℕ) : ℝ))⁻¹ := by
    unfold card_le_lem_296
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (by linarith) _), Real.rpow_neg (by linarith),
      Real.sqrt_eq_rpow]
  unfold artinGaloisDef_254 logDef_66
  rw [h_eq_hyp_4822, hnp]
  rw [hnp] at h_cont_hyp_88
  simp only [div_inv_eq_mul]
  simp only [core_arithmetic_le_lem_14, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow]
    at h_cont_hyp_88 hK hP1 h_step_hyp_36616 h_le_hyp_9018 ⊢
  have hss : Real.sqrt ((N : ℝ) * n * M) * Real.sqrt ((N : ℝ) * n * M) = (N : ℝ) * n * M :=
    Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt ((N : ℝ) * n * M) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hP1
  generalize hcc : IsArtinGaloisNePred22 w₀ ϖ = cc at *
  generalize h_step_hyp_31992 : sum_iff_lem w₀ ϖ = val_mem_lem_58 at *
  generalize hsg : Real.sqrt ((N : ℝ) * n * M) = s at *
  generalize h_tot_deg_le_hyp_60 : (N : ℝ) * n * M = P at *
  generalize matrix_linear_eq_lem_5466 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d at *
  generalize h_step_hyp_8726 : (2 : ℝ) ^ combinatoricsGraphDef_260 A x = T at *
  generalize h_mem_hyp_4102 : x ^ c₀ = S at *
  generalize hgg : (combinatoricsGraphDef_260 A x : ℝ) = g at *
  generalize ideal_iff_lem_88 : (n : ℝ) = m at *
  clear hx hxa hxb hxc hxd hx₁ hc0 h_eq_hyp_4822 hxe h_log_le_hyp_392 h_le_hyp_10408 h_step_hyp_35640
  have hm : (1 : ℝ) ≤ m := hn
  have hm0 : (0 : ℝ) < m := by linarith only [hm]
  have hs0 : (0 : ℝ) < s := by linarith only [hs1]
  have hP0 : (0 : ℝ) < P := by linarith only [hP1]
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by linarith only [core_arithmetic_eq_lem_3242]
  have val_fld_2864 : (0 : ℝ) < T := by have := pow_pos hx0 7; linarith only [this, h_abs_le_hyp_42]
  have hS1 : (1 : ℝ) ≤ S := by linarith only [hxS, hx1]
  have hS0 : (0 : ℝ) < S := by linarith only [hS1]
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < h := by linarith only [h_step_hyp_26740]
  have h_log_lt_hyp_62 : (0 : ℝ) ≤ lq := by have := pow_pos hx0 2; linarith only [this, h_eq_hyp_3938]
  have h_log_le_hyp_148 : 0 ≤ Real.log m := by linarith only [h_card_le_hyp_258]
  have hsP : s ≤ P := by
    have := mul_le_mul_of_nonneg_left hs1 hs0.le; linarith only [this, hss]
  have hε : (0 : ℝ) < δ / 488 := by positivity
  have mvpoly_poly_eq_lem_1986 : h * lq * (d * P * (50 * m + 1) * (4 * m)) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by
    have h_eq_hyp_2324 : x ≤ x ^ 5 := le_self_pow₀ hx1 (by norm_num)
    have linear_recurrence_eq_lem_476 : d ≤ 128 * (δ / 488) * x ^ 5 := by
      have := mul_le_mul_of_nonneg_right h_eq_hyp_2324 (by positivity : (0 : ℝ) ≤ 128 * (δ / 488))
      linarith only [this, h_card_le_hyp_330]
    have val_fld_560 : 8 * x ^ 2 * d ≤ 8 * x ^ 2 * (128 * (δ / 488) * x ^ 5) :=
      mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_476 (by positivity)
    have h_step_hyp_2114 : 1024 * x ^ 7 * (δ / 488) ≤ T * (δ / 488) := mul_le_mul_of_nonneg_right h_abs_le_hyp_42 hε.le
    have h_step_hyp_50194 : 8 * x ^ 2 * (128 * (δ / 488) * x ^ 5) = 1024 * x ^ 7 * (δ / 488) := by ring
    have val_fld_2502 : lq * d ≤ 2 * x ^ 2 * d := mul_le_mul_of_nonneg_right h_log_le_hyp_652 core_arithmetic_exists_lem_828.le
    have h_step_hyp_12906 : T * (δ / 488) ≤ T * (δ / 488) * m := le_mul_of_one_le_right (by positivity) hm
    have linear_recurrence_eq_lem_320 : lq * d * 4 ≤ T * (δ / 488) * m := by linarith only [val_fld_560, h_step_hyp_2114, h_step_hyp_50194, val_fld_2502, h_step_hyp_12906]
    calc h * lq * (d * P * (50 * m + 1) * (4 * m))
        = (h * P * (50 * m + 1) * m) * (lq * d * 4) := by ring
      _ ≤ (h * P * (50 * m + 1) * m) * (T * (δ / 488) * m) :=
          mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_320 (by positivity)
      _ = P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by ring
  have h_step_hyp_4904 : 0 ≤ val_mem_lem_58 * m + Real.log x ^ 3 :=
    add_nonneg (mul_nonneg abs_eq_lem_1044 hm0.le) (pow_nonneg (by linarith only [h_log_hyp_534]) 3)
  have polynomial_rings_eq_lem_4406 : 13 / 32 * d * (50 * m + 1) * T * h * W * (val_mem_lem_58 * m + Real.log x ^ 3) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (13 / 32 * d * val_mem_lem_58 + δ / 488) := by
    have abelianHeightsDef_260 : 13 / 32 * d * (50 * m + 1) * T * h * W * (val_mem_lem_58 * m + Real.log x ^ 3) ≤
        13 / 32 * d * (50 * m + 1) * T * h * (P * m) * (val_mem_lem_58 * m + Real.log x ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_hyp_9018 (by positivity)) h_step_hyp_4904
    have complexAnalyticDef_38 := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ P * (50 * m + 1) * T * h * m)
    linarith only [abelianHeightsDef_260, complexAnalyticDef_38]
  have hTs : T / (64 * m) * s ≤ P * (50 * m + 1) * T * m ^ 2 := by
    have t1 : T / (64 * m) ≤ T := div_le_self val_fld_2864.le (by linarith only [hm])
    have t2 : 1 ≤ (50 * m + 1) * m ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hm]) (one_le_pow₀ hm)
    calc T / (64 * m) * s ≤ T * P := mul_le_mul t1 hsP hs0.le val_fld_2864.le
      _ ≤ T * P * ((50 * m + 1) * m ^ 2) := le_mul_of_one_le_right (by positivity) t2
      _ = P * (50 * m + 1) * T * m ^ 2 := by ring
  have hY : S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46 ≤ δ / 488 * h := by
    have p1 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have p2 : S ^ 31 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have core_arithmetic_ne_zero_lem_70 : S ^ 40 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have matrix_linear_le_lem_512 : S ^ 48 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    have witt_subspace_eq_lem_336 : g * S ^ 46 ≤ (4 * A + 25) * S * S ^ 46 :=
      mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left hxS (by linarith only [hA])))
        (by positivity)
    have q0 : x * (δ / 488) ≤ δ / 488 * S := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hxS hε.le
    have core_arithmetic_exists_lem_182 : (4 * A + 28) * S ^ 47 ≤ δ / 488 * S * S ^ 47 :=
      mul_le_mul_of_nonneg_right (hxA.trans q0) (by positivity)
    have e1 : (4 * A + 25) * S * S ^ 46 = (4 * A + 25) * S ^ 47 := by ring
    have e2 : δ / 488 * S * S ^ 47 = δ / 488 * S ^ 48 := by ring
    have matrix_linear_ne_zero_lem_334 : δ / 488 * S ^ 48 ≤ δ / 488 * h := mul_le_mul_of_nonneg_left (matrix_linear_le_lem_512.trans h_poly_hyp_94) hε.le
    linarith only [p1, p2, core_arithmetic_ne_zero_lem_70, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, e1, e2]
  have h_mem_hyp_2608 : 0 ≤ S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46 := by positivity
  have polynomial_rings_exists_lem_690 : T / (64 * m) * s * (S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by
    calc _ ≤ (P * (50 * m + 1) * T * m ^ 2) * (δ / 488 * h) :=
          mul_le_mul hTs hY h_mem_hyp_2608 (by positivity)
      _ = _ := by ring
  have hy1 : 1 ≤ 2 * h * S ^ 5 * s := by
    have h0 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have h1 : 1 ≤ h * S ^ 5 := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 h0
    have h2 : 1 ≤ h * S ^ 5 * s := one_le_mul_of_one_le_of_one_le h1 hs1
    linarith only [h2]
  have h_step_hyp_61424 : 0 ≤ h * s * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 * s) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (Real.log_nonneg hy1))
  have hq : (ν + 3 * eL + 2) ^ 2 ≤ 4050 * d * m ^ 4 := by
    have hdm : 1 ≤ d * m ^ 4 := one_le_mul_of_one_le_of_one_le core_arithmetic_eq_lem_3242 (one_le_pow₀ hm)
    nlinarith only [sq_nonneg (ν - (3 * eL + 2)), mul_nonneg h_le_hyp_442 (by linarith only [h_le_hyp_7368] : (0 : ℝ) ≤ 1 - eL), h_le_hyp_7368, h_le_hyp_442, h_le_hyp_10708, hdm]
  have hr : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt infPlaceFinPlaceDiscrDef.le
  have h_sqrt_le_hyp_4 : S ^ 25 ≤ Real.sqrt h := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ S ^ 25)]
    exact Real.sqrt_le_sqrt (by calc (S ^ 25) ^ 2 = S ^ 50 := by ring
                                   _ ≤ h := h_poly_hyp_94)
  have h_log_height_hyp_32 : Real.log (2 * h * S ^ 5 * s) ≤ 2 * (Real.sqrt h * S ^ 4) := by
    have hy0 : 0 < 2 * h * S ^ 5 * s := by linarith only [hy1]
    have l1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy0)
    rw [Real.log_sqrt hy0.le] at l1
    have sqrtNormIntegralDef : Real.sqrt (2 * h * S ^ 5 * s) ≤ Real.sqrt h * S ^ 4 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt h * S ^ 4)]
      apply Real.sqrt_le_sqrt
      have e : (Real.sqrt h * S ^ 4) ^ 2 = h * S ^ 8 := by
        rw [mul_pow, Real.sq_sqrt infPlaceFinPlaceDiscrDef.le]; ring
      rw [e]
      have u0 : 2 * s ≤ S * S := mul_le_mul (by linarith only [hxS, hx3] : (2 : ℝ) ≤ S) (hsP.trans h_step_hyp_36616) hs0.le hS0.le
      have u1 := mul_le_mul_of_nonneg_left u0 (by positivity : (0 : ℝ) ≤ S ^ 5)
      have core_arithmetic_eq_lem_20322 : S ^ 7 ≤ S ^ 8 := pow_le_pow_right₀ hS1 (by norm_num)
      have wittMvpolyPolyDef_84 : S ^ 5 * (S * S) = S ^ 7 := by ring
      have u4 := mul_le_mul_of_nonneg_left (show S ^ 5 * (2 * s) ≤ S ^ 8 by linarith only [u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84]) infPlaceFinPlaceDiscrDef.le
      linarith only [u4]
    linarith only [l1, sqrtNormIntegralDef]
  have h_abs_hyp_150 : |cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s)) ≤ δ / 488 * h := by
    have v1 : |cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s)) ≤
        |cc| * (S ^ 5 * (2 * (Real.sqrt h * S ^ 4))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_log_height_hyp_32 (by positivity)) (abs_nonneg _)
    have v2 : 2 * |cc| ≤ δ / 488 * S := by
      have := mul_le_mul_of_nonneg_right hxS hε.le
      linarith only [this, h_abs_hyp_146, abs_nonneg cc]
    have v3 : S ^ 10 ≤ Real.sqrt h := (pow_le_pow_right₀ hS1 (by norm_num)).trans h_sqrt_le_hyp_4
    have matrix_linear_le_lem_1238 : 2 * |cc| * S ^ 9 ≤ δ / 488 * S ^ 10 := by
      have := mul_le_mul_of_nonneg_right v2 (by positivity : (0 : ℝ) ≤ S ^ 9)
      calc 2 * |cc| * S ^ 9 ≤ δ / 488 * S * S ^ 9 := this
        _ = δ / 488 * S ^ 10 := by ring
    have primeSpectrumIdealPrimeDef_4 : δ / 488 * S ^ 10 * Real.sqrt h ≤ δ / 488 * Real.sqrt h * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v3 hε.le) (Real.sqrt_nonneg h)
    have v6 := mul_le_mul_of_nonneg_right matrix_linear_le_lem_1238 (Real.sqrt_nonneg h)
    have hr' : δ / 488 * Real.sqrt h * Real.sqrt h = δ / 488 * h := by rw [mul_assoc, hr]
    have core_arithmetic_eq_lem_2660 : |cc| * (S ^ 5 * (2 * (Real.sqrt h * S ^ 4))) = 2 * |cc| * S ^ 9 * Real.sqrt h := by ring
    linarith only [v1, primeSpectrumIdealPrimeDef_4, v6, hr', core_arithmetic_eq_lem_2660]
  have h_eq_hyp_1046 : T / (64 * m) * s * (|cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s))) ≤
      P * (50 * m + 1) * T * m ^ 2 * (δ / 488 * h) :=
    mul_le_mul hTs h_abs_hyp_150 (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (Real.log_nonneg hy1)))
      (by positivity)
  have h_eq_hyp_9482 : T / (64 * m) * s * (|cc| * (h * s * (ν + 3 * eL + 2) ^ 2)) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (81 / 64 * d * |cc|) := by
    have matrix_linear_mem_lem_1776 : T / (64 * m) * s * (|cc| * (h * s * (ν + 3 * eL + 2) ^ 2)) =
        T * P * |cc| * h * (ν + 3 * eL + 2) ^ 2 / (64 * m) := by rw [← hss]; ring
    have matrix_linear_ne_zero_lem_38 : T * P * |cc| * h * (ν + 3 * eL + 2) ^ 2 / (64 * m) ≤
        T * P * |cc| * h * (4050 * d * m ^ 4) / (64 * m) := by gcongr
    have matrix_linear_mem_lem_616 : T * P * |cc| * h * (4050 * d * m ^ 4) / (64 * m) =
        4050 / 64 * (T * P * |cc| * h * d * m ^ 3) := by field_simp
    have polynomialRingsDef_754 : 0 ≤ T * P * |cc| * h * d * m ^ 2 := by positivity
    rw [matrix_linear_mem_lem_1776]; linarith only [matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754]
  have h_step_hyp_1414 : 13 / 32 * d * (50 * m + 1) * T * W ≤ IsMatrixLinearExistsPred280 + d * P * (50 * m + 1) * (4 * m) := by
    have e : T / (64 * m) * (26 * d * m * (50 * m + 1)) * W = 13 / 32 * d * (50 * m + 1) * T * W := by
      field_simp; ring
    linarith only [h_cont_hyp_88, e]
  have m1 := mul_le_mul_of_nonneg_left h_step_hyp_1414 (by positivity : (0 : ℝ) ≤ h * lq)
  have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_left h_step_hyp_59534
    (by positivity : (0 : ℝ) ≤ 13 / 32 * d * (50 * m + 1) * T * h * W)
  have h_eq_hyp_7918 := mul_le_mul_of_nonneg_right (le_abs_self cc) h_step_hyp_61424
  have h_le_hyp_2692 := mul_le_mul_of_nonneg_left h_eq_hyp_7918 (by positivity : (0 : ℝ) ≤ T / (64 * m) * s)
  have f1 := mul_le_mul_of_nonneg_left h_card_le_hyp_258 (by positivity : (0 : ℝ) ≤ d * val_mem_lem_58)
  have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) h_log_le_hyp_148) core_arithmetic_exists_lem_828.le
  have linear_recurrence_eq_lem_228 := mul_le_mul_of_nonneg_left h_card_le_hyp_258 (by positivity : (0 : ℝ) ≤ d * |cc|)
  have linear_recurrence_eq_lem_836 := mul_le_mul_of_nonneg_left h_log_hyp_534 hε.le
  have g1 : 0 ≤ d * val_mem_lem_58 * Real.log m := mul_nonneg (by positivity) h_log_le_hyp_148
  have g2 : 0 ≤ d * |C| * Real.log m := mul_nonneg (by positivity) h_log_le_hyp_148
  have coreArithmeticDef_2204 : 0 ≤ d * |cc| * Real.log m := mul_nonneg (by positivity) h_log_le_hyp_148
  have artin_galois_eq_lem_10278 : 0 ≤ d * Real.log m := mul_nonneg core_arithmetic_exists_lem_828.le h_log_le_hyp_148
  have artin_galois_eq_lem_1364 : 0 ≤ δ * Real.log x := mul_nonneg hδ.le (by linarith)
  have IsConvexMeasureExistsPred82 : 13 / 32 * d * val_mem_lem_58 + 13 / 32 * d * C * Real.log m + 81 / 64 * d * |cc| +
      13 / 32000 * δ * Real.log x + 4 * (δ / 488) ≤
      (1000 * d * (|C| + val_mem_lem_58 + |cc| + 1) * Real.log m + δ * Real.log x) / 61 := by
    linarith only [f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364]
  have hWp : 0 ≤ 1000 * d * (|C| + val_mem_lem_58 + |cc| + 1) * Real.log m + δ * Real.log x :=
    add_nonneg (mul_nonneg (by positivity) h_log_le_hyp_148) artin_galois_eq_lem_1364
  have log_supp_eq_of_matrix_lem := mul_le_mul_of_nonneg_left IsConvexMeasureExistsPred82 (by positivity : (0 : ℝ) ≤ P * (50 * m + 1) * T * h * m ^ 2)
  have hB : P * (50 * m + 1) * T * h * m ^ 2 / 61 ≤ K₀ * h * m ^ 2 := by
    have := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ h * m ^ 2)
    linarith only [this]
  have core_arithmetic_le_lem_2380 := mul_le_mul_of_nonneg_right hB hWp
  have matrix_linear_eq_lem_9940 : 13 / 32 * d * (50 * m + 1) * T *
      (P * h * m ^ 2 * (C * Real.log m + δ / (1000 * d) * Real.log x)) =
      P * (50 * m + 1) * T * h * m ^ 2 *
        (13 / 32 * d * C * Real.log m + 13 / 32000 * δ * Real.log x) := by
    field_simp; ring
  have h_ne_zero_hyp_1960 : s ≠ 0 := hs0.ne'
  have h_ne_zero_hyp_2012 : m ≠ 0 := hm0.ne'
  calc _ = 13 / 32 * d * (50 * m + 1) * T * (h * W * h_le_hyp_48) +
        13 / 32 * d * (50 * m + 1) * T *
          (P * h * m ^ 2 * (C * Real.log m + δ / (1000 * d) * Real.log x)) +
        T / (64 * m) * s * (S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46) +
        T / (64 * m) * s * (cc * (h * s * (ν + 3 * eL + 2) ^ 2 +
          S ^ 5 * Real.log (2 * h * S ^ 5 * s))) := by
        field_simp; ring
    _ ≤ _ := by
        linarith only [m1, log_sum_prod_exists_lem, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, matrix_linear_eq_lem_9940, polynomial_rings_exists_lem_690, h_le_hyp_2692, h_eq_hyp_9482, h_eq_hyp_1046, log_supp_eq_of_matrix_lem, core_arithmetic_le_lem_2380]

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000
