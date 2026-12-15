module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs3154
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem artin_galois_eq_lem_9872 (m : ℕ) : NumberField.house (((m : 𝓞 L) : L)) = m := by
  have h := NumberField.house_intCast (K := L) (m : ℤ)
  simpa using h

set_option maxHeartbeats 800000 in
theorem card_le_lem_134 {w : CombinatoricsGraphNs232 L} {c₂ cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) (hc : 1 ≤ c₂) {N : ℕ}
    (hN : K.SchemesCurvesNs40 N) (hY : 1 ≤ sc.Y) :
    ∃ N₁ ρ : ℕ, K.Γ ^ 2 ∣ N ∧ K.Γ ^ 2 ∣ N₁ ∧ K.Γ ^ 2 ∣ ρ ∧ 1 < K.Γ ∧ 0 < N / K.Γ ^ 2 ∧ 0 < N₁ / K.Γ ^ 2 ∧
      N₁ ≤ N ∧ K.IsLogCardNeZeroPred2 N₁ ∧ K.IsLogCardNeZeroPred2 ρ ∧ K.IsLogCardNeZeroPred2 (N / K.Γ ^ 2) ∧
      N / K.Γ ^ 2 * K.Γ ≤ 2 * N₁ ∧ ρ * K.Γ ≤ 2 * N₁ ∧
      (Fintype.card w.D : ℝ) * N₁ / N ≤ sc.τ / 4 ∧
      (Fintype.card w.D : ℝ) * (w.artinGaloisDef_1328 * ((w.artinGaloisDef_1328 * (artinGaloisDef_310 p : ℕ)) * (w.artinGaloisDef_1328 * Fintype.card w.D * ρ))) / N₁ ≤ sc.τ / 4 ∧
      Real.log (1 + NumberField.house (((K.Γ ^ 2 : ℕ) : 𝓞 L) : L)) ≤ sc.T ^ 2 ∧
      Real.log (1 + w.artinGaloisDef_1328 * (artinGaloisDef_310 p : ℕ)) ≤ sc.T ^ 2 := by
  classical
  obtain ⟨⟨⟨-, h_mem_hyp_2884⟩, -, -, h_step_hyp_55652, h_le_hyp_10894, -, -, -, -⟩, -⟩ := K.exp_eventually_lem_18
  have hT := K.T_eq
  have h_coeff_sum_eq_hyp := K.prop_fld_1224
  have h_diff_on_diff_hyp_14 : K.prop_fld_1632.Y = sc.Y := K.val_fld_6466.2.2.1
  have hn : K.prop_fld_1632.n = sc.n := K.val_fld_6466.2.1
  have val_fld_2864 : K.prop_fld_1632.T = sc.T := K.val_fld_6466.2.2.2.1
  obtain ⟨val_fld_4070, hdvd, h_mem_hyp_2742, h_step_hyp_28600⟩ := hN
  rw [h_diff_on_diff_hyp_14, hn, val_fld_2864] at h_mem_hyp_2742
  have h_le_hyp_13692 := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have h_mem_hyp_3552 : sc.T ≤ g.β := (le_self_pow₀ val_fld_5822 (by omega)).trans h_step_hyp_55652
  have h_le_hyp_9146 : val_fld_3224 ^ 30 ≤ g.β := by rw [← hT]; exact h_mem_hyp_3552
  have h_le_hyp_5544 : val_fld_3224 ≤ sc.T := by rw [hT]; exact le_self_pow₀ (by linarith) (by norm_num)
  have h_lt_hyp_2036 : 0 < g.β := g.val_fld_5168
  have h_le_hyp_2086 : 100 ≤ g.β := by linarith
  have hS : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P0, hP0⟩ := hS
  have h_le_hyp_11400 : sc.lo ≤ sc.Y := (sc.computable_exists_lem_38 P0 hP0).1.trans (sc.computable_exists_lem_38 P0 hP0).2
  have h_le_hyp_13232 : 10000 ≤ g.β * val_fld_3224 := by
    have h1 : (100 : ℝ) * 100 ≤ g.β * val_fld_3224 := mul_le_mul h_le_hyp_2086 h_coeff_sum_eq_hyp (by norm_num) (by linarith)
    linarith
  have h_le_hyp_3942 : g.β * val_fld_3224 ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_le_hyp_5544 h_lt_hyp_2036.le
  have h_le_hyp_6956 : 1 ≤ g.β * sc.T := by linarith
  have h_le_hyp_8826 : g.β * val_fld_3224 ≤ sc.Y :=
    h_le_hyp_3942.trans ((le_self_pow₀ h_le_hyp_6956 (by omega)).trans (h_le_hyp_10894.trans h_le_hyp_11400))
  have h_le_hyp_11368 : 1 ≤ sc.Y := hY
  have h_log_hyp_74 : Real.log sc.Y ≤ sc.T := by
    have h0 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_le_hyp_11368
    have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
    exact (le_mul_of_one_le_left h0 hn1).trans sc.log_le_fld_60
  have h_log_le_hyp_372 : Real.log (g.β * val_fld_3224) ≤ sc.T :=
    (Real.log_le_log (by linarith) h_le_hyp_8826).trans h_log_hyp_74
  have val_fld_4290 : (g.β * val_fld_3224) ^ 3 ≤ (K.Γ : ℝ) := K.val_fld_6442
  have val_fld_2790 : (K.Γ : ℝ) ≤ (g.β * val_fld_3224) ^ 4 := K.val_fld_2364
  have h_le_hyp_7464 : g.β ^ 3 * val_fld_3224 ^ 3 ≤ (K.Γ : ℝ) := by rw [← mul_pow]; exact val_fld_4290
  have h_le_hyp_9906 : 10000 ≤ (K.Γ : ℝ) :=
    h_le_hyp_13232.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans val_fld_4290)
  have h_lt_hyp_2122 : 0 < (K.Γ : ℝ) := by linarith
  have h_lt_hyp_2302 : 0 < K.Γ := by exact_mod_cast h_lt_hyp_2122
  have h_lt_hyp_332 := sc.core_arithmetic_lt_lem_244
  have h_step_hyp_38728 : 1 ≤ sc.τ * g.β := by
    have h1 := mul_le_mul_of_nonneg_right h_mem_hyp_2884 h_lt_hyp_2036.le
    rwa [inv_mul_cancel₀ h_lt_hyp_2036.ne'] at h1
  have h_step_hyp_39088 : g.β ^ 2 * val_fld_3224 ^ 3 ≤ sc.τ * (K.Γ : ℝ) := by
    calc g.β ^ 2 * val_fld_3224 ^ 3 ≤ (sc.τ * g.β) * (g.β ^ 2 * val_fld_3224 ^ 3) :=
          le_mul_of_one_le_left (by positivity) h_step_hyp_38728
      _ = sc.τ * (g.β ^ 3 * val_fld_3224 ^ 3) := by ring
      _ ≤ sc.τ * (K.Γ : ℝ) := mul_le_mul_of_nonneg_left h_le_hyp_7464 h_lt_hyp_332.le
  have h_le_hyp_14818 : 4 ≤ val_fld_3224 ^ 27 := by
    calc (4 : ℝ) ≤ val_fld_3224 := by linarith
      _ ≤ val_fld_3224 ^ 27 := le_self_pow₀ (by linarith) (by norm_num)
  have h_le_hyp_13660 : 4 * val_fld_3224 ^ 3 ≤ g.β := by
    calc 4 * val_fld_3224 ^ 3 ≤ val_fld_3224 ^ 27 * val_fld_3224 ^ 3 := by gcongr
      _ = val_fld_3224 ^ 30 := by ring
      _ ≤ g.β := h_le_hyp_9146
  have h_lt_hyp_1854 : g.β ≤ g.β ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h_eq_hyp_6070 : 4 * val_fld_3224 ^ 6 ≤ sc.τ * (K.Γ : ℝ) := by
    calc 4 * val_fld_3224 ^ 6 = (4 * val_fld_3224 ^ 3) * val_fld_3224 ^ 3 := by ring
      _ ≤ g.β * val_fld_3224 ^ 3 := by gcongr
      _ ≤ g.β ^ 2 * val_fld_3224 ^ 3 := by gcongr
      _ ≤ sc.τ * (K.Γ : ℝ) := h_step_hyp_39088
  have h_le_hyp_13652 : 100 ≤ w.artinGaloisDef_1328 := w.val_fld_6436.hundred
  have h_card_le_hyp_408 : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.convex_measure_le_lem_1108
  have h_step_hyp_54798 : w.artinGaloisDef_1328 < (artinGaloisDef_310 p : ℝ) := K.val_fld_6314
  have core_arithmetic_eq_lem_3242 : 1 ≤ Fintype.card w.D := w.card_lt_lem
  have hP1 : (1 : ℝ) ≤ (artinGaloisDef_310 p : ℝ) := by linarith
  have h_step_hyp_50318 : (artinGaloisDef_310 p : ℝ) ≤ val_fld_3224 := (le_self_pow₀ hP1 (by omega)).trans K.abs_eq_zero_lem_264
  have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ val_fld_3224 := by linarith
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ val_fld_3224 := by linarith
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  generalize h_step_hyp_12108 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF : ℝ) = A at h_mem_hyp_2742
  have hA1 : 1 ≤ A := by
    rw [← h_step_hyp_12108]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_hyp_11368) (Real.one_le_rpow h_le_hyp_6956 (Nat.cast_nonneg _))
  have h_le_hyp_1976 : (K.Γ : ℝ) ^ 4 ≤ N := (le_mul_of_one_le_left (by positivity) hA1).trans h_mem_hyp_2742
  have val_fld_2938 : (1 : ℝ) ≤ (K.Γ : ℝ) := by linarith
  have h_le_hyp_506 : (K.Γ : ℝ) ^ 2 ≤ (K.Γ : ℝ) ^ 4 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have h_step_hyp_21148 : (K.Γ : ℝ) ^ 3 ≤ (K.Γ : ℝ) ^ 4 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have h_le_hyp_1680 : (2 : ℝ) ≤ (K.Γ : ℝ) ^ 2 := by
    have h1 : (K.Γ : ℝ) ≤ (K.Γ : ℝ) ^ 2 := le_self_pow₀ val_fld_2938 (by norm_num)
    linarith
  have h_le_hyp_1950 : (0 : ℝ) < N := by positivity
  obtain ⟨matrix_linear_ne_zero_lem_334, hq3⟩ : ∃ q : ℕ, q = N / K.Γ ^ 3 := ⟨_, rfl⟩
  obtain ⟨core_arithmetic_exists_lem_1208, hq4⟩ : ∃ q : ℕ, q = N / K.Γ ^ 4 := ⟨_, rfl⟩
  have matrix_linear_eq_lem_9940 : (K.Γ : ℝ) ^ 3 * matrix_linear_ne_zero_lem_334 + ((N % K.Γ ^ 3 : ℕ) : ℝ) = N := by
    rw [hq3]; exact_mod_cast Nat.div_add_mod N (K.Γ ^ 3)
  have abelian_heights_eq_lem_2914 : ((N % K.Γ ^ 3 : ℕ) : ℝ) < (K.Γ : ℝ) ^ 3 := by
    exact_mod_cast Nat.mod_lt N (pow_pos h_lt_hyp_2302 3)
  have matrix_linear_eq_lem_662 : (K.Γ : ℝ) ^ 4 * core_arithmetic_exists_lem_1208 + ((N % K.Γ ^ 4 : ℕ) : ℝ) = N := by
    rw [hq4]; exact_mod_cast Nat.div_add_mod N (K.Γ ^ 4)
  have val_fld_1812 : ((N % K.Γ ^ 4 : ℕ) : ℝ) < (K.Γ : ℝ) ^ 4 := by
    exact_mod_cast Nat.mod_lt N (pow_pos h_lt_hyp_2302 4)
  have matrix_linear_le_lem_238 : (0 : ℝ) ≤ ((N % K.Γ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have matrix_linear_le_lem_1950 : (0 : ℝ) ≤ ((N % K.Γ ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_13228 : (1 : ℝ) ≤ core_arithmetic_exists_lem_1208 := by
    have h1 : (0 : ℝ) < core_arithmetic_exists_lem_1208 := by
      by_contra h
      have h0 : (core_arithmetic_exists_lem_1208 : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
      rw [h0] at matrix_linear_eq_lem_662
      linarith
    have h2 : 0 < core_arithmetic_exists_lem_1208 := by exact_mod_cast h1
    exact_mod_cast h2
  have h_le_hyp_9868 : ((K.Γ ^ 2 * (matrix_linear_ne_zero_lem_334 + 1) : ℕ) : ℝ) = (K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1) := by push_cast; ring
  have hρr : ((K.Γ ^ 2 * core_arithmetic_exists_lem_1208 : ℕ) : ℝ) = (K.Γ : ℝ) ^ 2 * core_arithmetic_exists_lem_1208 := by push_cast; ring
  have h_lt_hyp_982 : (0 : ℝ) < (K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1) := by positivity
  have h_eq_hyp_2166 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1)) = (K.Γ : ℝ) ^ 3 * matrix_linear_ne_zero_lem_334 + (K.Γ : ℝ) ^ 3 := by ring
  have h_lt_hyp_516 : (N : ℝ) < (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1)) := by
    rw [h_eq_hyp_2166]; linarith
  have h_val_hyp_138 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1)) ≤ N + (K.Γ : ℝ) ^ 3 := by
    rw [h_eq_hyp_2166]; linarith
  have h_le_hyp_12554 : (K.Γ : ℝ) ^ 3 ≤ ((K.Γ : ℝ) - 1) * N := by
    calc (K.Γ : ℝ) ^ 3 ≤ (K.Γ : ℝ) ^ 3 * (((K.Γ : ℝ) - 1) * (K.Γ : ℝ)) :=
          le_mul_of_one_le_right (by positivity)
            (by have h1 := mul_le_mul (by linarith : (1 : ℝ) ≤ (K.Γ : ℝ) - 1) val_fld_2938 (by norm_num) (by linarith)
                linarith)
      _ = ((K.Γ : ℝ) - 1) * (K.Γ : ℝ) ^ 4 := by ring
      _ ≤ ((K.Γ : ℝ) - 1) * N := mul_le_mul_of_nonneg_left h_le_hyp_1976 (by linarith)
  have h_dvd_hyp_136 : (K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1) ≤ N := by
    refine le_of_mul_le_mul_left ?_ h_lt_hyp_2122
    have h1 : ((K.Γ : ℝ) - 1) * N = (K.Γ : ℝ) * N - N := by ring
    linarith
  have h_le_hyp_6354 : (K.Γ : ℝ) ^ 2 * core_arithmetic_exists_lem_1208 * (K.Γ : ℝ) < (K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1) := by
    refine lt_of_mul_lt_mul_left ?_ h_lt_hyp_2122.le
    have h1 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * core_arithmetic_exists_lem_1208 * (K.Γ : ℝ)) = (K.Γ : ℝ) ^ 4 * core_arithmetic_exists_lem_1208 := by ring
    rw [h1]; linarith
  have h_le_hyp_5628 : (0 : ℝ) ≤ core_arithmetic_exists_lem_1208 := Nat.cast_nonneg _
  have h_le_hyp_12874 : (K.Γ : ℝ) ^ 2 * core_arithmetic_exists_lem_1208 ≤ N := by
    have h1 := mul_le_mul_of_nonneg_right h_le_hyp_506 h_le_hyp_5628
    linarith
  have h_le_hyp_9232 : A ≤ (K.Γ : ℝ) ^ 2 * core_arithmetic_exists_lem_1208 := by
    have h1 : A < core_arithmetic_exists_lem_1208 + 1 := by
      by_contra h
      have h2 : (core_arithmetic_exists_lem_1208 : ℝ) + 1 ≤ A := not_lt.1 h
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_pos h_lt_hyp_2122 4).le
      have h4 : ((core_arithmetic_exists_lem_1208 : ℝ) + 1) * (K.Γ : ℝ) ^ 4 = (K.Γ : ℝ) ^ 4 * core_arithmetic_exists_lem_1208 + (K.Γ : ℝ) ^ 4 := by ring
      linarith
    have h5 := mul_le_mul_of_nonneg_right h_le_hyp_1680 h_le_hyp_5628
    linarith
  have h_le_hyp_8360 : A ≤ (K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1) := by
    have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := by linarith
    have h1 : (K.Γ : ℝ) ^ 3 * (A * (K.Γ : ℝ)) < (K.Γ : ℝ) ^ 3 * ((matrix_linear_ne_zero_lem_334 : ℝ) + 1) := by
      have h2 : (K.Γ : ℝ) ^ 3 * (A * (K.Γ : ℝ)) = A * (K.Γ : ℝ) ^ 4 := by ring
      have h3 : (K.Γ : ℝ) ^ 3 * ((matrix_linear_ne_zero_lem_334 : ℝ) + 1) = (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1)) := by ring
      rw [h2, h3]; linarith
    have h4 : A * (K.Γ : ℝ) < (matrix_linear_ne_zero_lem_334 : ℝ) + 1 := lt_of_mul_lt_mul_left h1 (by positivity)
    have h5 : A ≤ A * (K.Γ : ℝ) := le_mul_of_one_le_right h_ne_zero_hyp_1368 val_fld_2938
    have core_arithmetic_eq_lem_23628 : (matrix_linear_ne_zero_lem_334 : ℝ) + 1 ≤ (K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have h_eq_hyp_5330 : ((N / K.Γ ^ 2 : ℕ) : ℝ) = N / (K.Γ : ℝ) ^ 2 := by
    rw [Nat.cast_div hdvd (by positivity)]; push_cast; ring
  have h_supp_mem_hyp_60 : (K.Γ : ℝ) ^ 2 * (N / (K.Γ : ℝ) ^ 2) = N := by field_simp
  have h_step_hyp_57970 : ∀ M : ℕ, 0 < M → A ≤ (M : ℝ) → M ≤ N → K.IsLogCardNeZeroPred2 M := by
    intro M hM h_mem_hyp_2498 hMN
    unfold ArtinGaloisNs1510.IsLogCardNeZeroPred2
    refine ⟨hM.ne', ?_, ?_⟩
    · rw [h_diff_on_diff_hyp_14, hn, val_fld_2864, h_step_hyp_12108]; exact h_mem_hyp_2498
    · have hMr : (0 : ℝ) < M := by exact_mod_cast hM
      have h_le_hyp_4992 : (M : ℝ) ≤ N := by exact_mod_cast hMN
      calc (Fintype.card w.D : ℝ) * Real.log M ≤ Fintype.card w.D * Real.log N :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hMr h_le_hyp_4992) core_arithmetic_exists_lem_828
        _ ≤ val_fld_3224 := h_step_hyp_28600
  have h_step_hyp_21590 : K.Γ ^ 2 * (matrix_linear_ne_zero_lem_334 + 1) ≤ N := by
    have h1 : ((K.Γ ^ 2 * (matrix_linear_ne_zero_lem_334 + 1) : ℕ) : ℝ) ≤ N := by rw [h_le_hyp_9868]; exact h_dvd_hyp_136
    exact_mod_cast h1
  have h_le_hyp_14238 : K.Γ ^ 2 * core_arithmetic_exists_lem_1208 ≤ N := by
    have h1 : ((K.Γ ^ 2 * core_arithmetic_exists_lem_1208 : ℕ) : ℝ) ≤ N := by rw [hρr]; exact h_le_hyp_12874
    exact_mod_cast h1
  have hs0 : 0 < N / K.Γ ^ 2 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero val_fld_4070) hdvd) (pow_pos h_lt_hyp_2302 2)
  refine ⟨K.Γ ^ 2 * (matrix_linear_ne_zero_lem_334 + 1), K.Γ ^ 2 * core_arithmetic_exists_lem_1208, hdvd, dvd_mul_right _ _, dvd_mul_right _ _, ?_, hs0, ?_, h_step_hyp_21590,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) < K.Γ by linarith)
  · rw [Nat.mul_div_cancel_left _ (pow_pos h_lt_hyp_2302 2)]; omega
  · refine h_step_hyp_57970 _ (Nat.mul_pos (pow_pos h_lt_hyp_2302 2) (Nat.succ_pos _)) ?_ h_step_hyp_21590
    rw [h_le_hyp_9868]; exact h_le_hyp_8360
  · refine h_step_hyp_57970 _ ?_ ?_ h_le_hyp_14238
    · have h1 : (0 : ℝ) < ((K.Γ ^ 2 * core_arithmetic_exists_lem_1208 : ℕ) : ℝ) := by rw [hρr]; positivity
      exact_mod_cast h1
    · rw [hρr]; exact h_le_hyp_9232
  · refine h_step_hyp_57970 _ hs0 ?_ (Nat.div_le_self _ _)
    rw [h_eq_hyp_5330]
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left h_le_hyp_506 (by linarith : (0 : ℝ) ≤ A)
    linarith
  · have h1 : ((N / K.Γ ^ 2 : ℕ) : ℝ) * (K.Γ : ℝ) ≤ 2 * ((K.Γ ^ 2 * (matrix_linear_ne_zero_lem_334 + 1) : ℕ) : ℝ) := by
      rw [h_eq_hyp_5330, h_le_hyp_9868]
      have h2 : (N : ℝ) / (K.Γ : ℝ) ^ 2 * (K.Γ : ℝ) = N / (K.Γ : ℝ) := by field_simp
      rw [h2, div_le_iff₀ h_lt_hyp_2122]
      have h3 : 2 * ((K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1)) * (K.Γ : ℝ) =
          (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1)) + (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1)) := by ring
      have h4 : 0 < (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1)) := by positivity
      linarith
    exact_mod_cast h1
  · have h1 : ((K.Γ ^ 2 * core_arithmetic_exists_lem_1208 : ℕ) : ℝ) * (K.Γ : ℝ) ≤ 2 * ((K.Γ ^ 2 * (matrix_linear_ne_zero_lem_334 + 1) : ℕ) : ℝ) := by
      rw [hρr, h_le_hyp_9868]; linarith
    exact_mod_cast h1
  · rw [h_le_hyp_9868, div_le_iff₀ h_le_hyp_1950]
    have h_dvd_hyp_98 : 8 * (Fintype.card w.D : ℝ) ≤ sc.τ * (K.Γ : ℝ) := by
      have h_step_hyp_48100 : (2 : ℝ) ≤ val_fld_3224 ^ 5 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have h_eq_hyp_32 : 8 * val_fld_3224 ≤ 4 * val_fld_3224 ^ 6 := by
        have h_step_hyp_13094 := mul_le_mul_of_nonneg_left h_step_hyp_48100 (by linarith : (0 : ℝ) ≤ val_fld_3224)
        have h12 : val_fld_3224 * val_fld_3224 ^ 5 = val_fld_3224 ^ 6 := by ring
        linarith
      linarith
    refine le_of_mul_le_mul_left ?_ h_lt_hyp_2122
    calc (K.Γ : ℝ) * ((Fintype.card w.D : ℝ) * ((K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1)))
        = (Fintype.card w.D : ℝ) * ((K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1))) := by ring
      _ ≤ (Fintype.card w.D : ℝ) * (2 * N) :=
          mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_828
      _ = (8 * (Fintype.card w.D : ℝ)) * N / 4 := by ring
      _ ≤ (sc.τ * (K.Γ : ℝ)) * N / 4 := by gcongr
      _ = (K.Γ : ℝ) * (sc.τ / 4 * N) := by ring
  · rw [hρr, h_le_hyp_9868, div_le_iff₀ h_lt_hyp_982]
    have hnum : (Fintype.card w.D : ℝ) * (w.artinGaloisDef_1328 * ((w.artinGaloisDef_1328 * (artinGaloisDef_310 p : ℕ)) *
        (w.artinGaloisDef_1328 * Fintype.card w.D * ((K.Γ : ℝ) ^ 2 * core_arithmetic_exists_lem_1208)))) =
        ((Fintype.card w.D : ℝ) * Fintype.card w.D * w.artinGaloisDef_1328 ^ 3 * (artinGaloisDef_310 p : ℕ)) * ((K.Γ : ℝ) ^ 2 * core_arithmetic_exists_lem_1208) := by
      ring
    have h_step_hyp_40776 : (Fintype.card w.D : ℝ) * Fintype.card w.D * w.artinGaloisDef_1328 ^ 3 * (artinGaloisDef_310 p : ℕ) ≤ val_fld_3224 ^ 6 := by
      have h_diff_on_diff_hyp_6 : (Fintype.card w.D : ℝ) * Fintype.card w.D ≤ val_fld_3224 * val_fld_3224 :=
        mul_le_mul h_step_hyp_60940 h_step_hyp_60940 core_arithmetic_exists_lem_828 (by linarith)
      have hc3 : w.artinGaloisDef_1328 ^ 3 ≤ val_fld_3224 ^ 3 := pow_le_pow_left₀ (by linarith) h_card_hyp_30 3
      calc (Fintype.card w.D : ℝ) * Fintype.card w.D * w.artinGaloisDef_1328 ^ 3 * (artinGaloisDef_310 p : ℕ)
          ≤ val_fld_3224 * val_fld_3224 * val_fld_3224 ^ 3 * val_fld_3224 :=
            mul_le_mul (mul_le_mul h_diff_on_diff_hyp_6 hc3 (by positivity) (by positivity)) h_step_hyp_50318 (by positivity)
              (by positivity)
        _ = val_fld_3224 ^ 6 := by ring
    rw [hnum]
    have h_lt_hyp_894 : (0 : ℝ) ≤ (K.Γ : ℝ) ^ 2 * core_arithmetic_exists_lem_1208 := by positivity
    refine le_of_mul_le_mul_left ?_ h_lt_hyp_2122
    calc (K.Γ : ℝ) * (((Fintype.card w.D : ℝ) * Fintype.card w.D * w.artinGaloisDef_1328 ^ 3 * (artinGaloisDef_310 p : ℕ)) *
          ((K.Γ : ℝ) ^ 2 * core_arithmetic_exists_lem_1208))
        ≤ (K.Γ : ℝ) * (val_fld_3224 ^ 6 * ((K.Γ : ℝ) ^ 2 * core_arithmetic_exists_lem_1208)) := by gcongr
      _ = val_fld_3224 ^ 6 * ((K.Γ : ℝ) ^ 2 * core_arithmetic_exists_lem_1208 * (K.Γ : ℝ)) := by ring
      _ ≤ val_fld_3224 ^ 6 * ((K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1)) := by gcongr
      _ = (4 * val_fld_3224 ^ 6) * ((K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1)) / 4 := by ring
      _ ≤ (sc.τ * (K.Γ : ℝ)) * ((K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1)) / 4 := by gcongr
      _ = (K.Γ : ℝ) * (sc.τ / 4 * ((K.Γ : ℝ) ^ 2 * (matrix_linear_ne_zero_lem_334 + 1))) := by ring
  · rw [artin_galois_eq_lem_9872]
    push_cast
    have h1 : 1 + (K.Γ : ℝ) ^ 2 ≤ (g.β * val_fld_3224) ^ 12 := by
      calc 1 + (K.Γ : ℝ) ^ 2 ≤ (K.Γ : ℝ) ^ 3 := by
            have h2 := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ (K.Γ : ℝ)) (by positivity : (0 : ℝ) ≤ (K.Γ : ℝ) ^ 2)
            have h3 : (K.Γ : ℝ) * (K.Γ : ℝ) ^ 2 = (K.Γ : ℝ) ^ 3 := by ring
            linarith
        _ ≤ ((g.β * val_fld_3224) ^ 4) ^ 3 := pow_le_pow_left₀ h_lt_hyp_2122.le val_fld_2790 3
        _ = (g.β * val_fld_3224) ^ 12 := by ring
    calc Real.log (1 + (K.Γ : ℝ) ^ 2) ≤ Real.log ((g.β * val_fld_3224) ^ 12) := Real.log_le_log (by positivity) h1
      _ = 12 * Real.log (g.β * val_fld_3224) := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * sc.T := by linarith
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc.T ^ 2 := by ring
  · have h1 : 1 + w.artinGaloisDef_1328 * (artinGaloisDef_310 p : ℕ) ≤ (g.β * val_fld_3224) ^ 2 := by
      have h2 : w.artinGaloisDef_1328 * (artinGaloisDef_310 p : ℕ) ≤ val_fld_3224 * val_fld_3224 := mul_le_mul h_card_hyp_30 h_step_hyp_50318 (by linarith) (by linarith)
      have h3 : (2 : ℝ) * (val_fld_3224 * val_fld_3224) ≤ (g.β * val_fld_3224) ^ 2 := by
        have h4 : (g.β * val_fld_3224) ^ 2 = (g.β * g.β) * (val_fld_3224 * val_fld_3224) := by ring
        rw [h4]
        have core_arithmetic_eq_lem_23628 : (2 : ℝ) ≤ g.β * g.β := by
          have h7 := mul_le_mul h_le_hyp_2086 h_le_hyp_2086 (by norm_num) (by linarith)
          linarith
        exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (by positivity)
      have h5 : (1 : ℝ) ≤ val_fld_3224 * val_fld_3224 := by
        have h7 := mul_le_mul h_coeff_sum_eq_hyp h_coeff_sum_eq_hyp (by norm_num) (by linarith)
        linarith
      linarith
    calc Real.log (1 + w.artinGaloisDef_1328 * (artinGaloisDef_310 p : ℕ)) ≤ Real.log ((g.β * val_fld_3224) ^ 2) :=
          Real.log_le_log (by have h2 : 0 ≤ w.artinGaloisDef_1328 * (artinGaloisDef_310 p : ℕ) := mul_nonneg (by linarith) (by linarith); linarith) h1
      _ = 2 * Real.log (g.β * val_fld_3224) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * sc.T := by linarith
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc.T ^ 2 := by ring

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs3154
