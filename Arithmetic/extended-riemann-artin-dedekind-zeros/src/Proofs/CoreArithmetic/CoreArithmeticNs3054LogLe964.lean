module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs3054

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200
theorem log_le_lem_964 {x lo : ℝ} (hx : 1 ≤ x) :
    ∃ Q : ℕ, 0 < Q ∧ x ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ max (Real.log x) lo + Real.log 2 := by
  set M := max x (Real.exp lo) with hM
  have hM1 : 1 ≤ M := le_trans hx (le_max_left _ _)
  have prop_fld_1538 : 0 < M := by linarith
  refine ⟨⌈M⌉₊, Nat.ceil_pos.mpr prop_fld_1538, (le_max_left _ _).trans (Nat.le_ceil _), ?_, ?_⟩
  · have hQ : Real.exp lo ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    have := Real.log_le_log (Real.exp_pos lo) hQ
    rwa [Real.log_exp] at this
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one prop_fld_1538.le
      linarith
    have hc0 : (0 : ℝ) < ⌈M⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr prop_fld_1538
    have h_log_le_hyp_124 : Real.log M ≤ max (Real.log x) lo := by
      rcases le_total x (Real.exp lo) with h | h
      · rw [hM, max_eq_right h, Real.log_exp]; exact le_max_right _ _
      · rw [hM, max_eq_left h]; exact le_max_left _ _
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hc0 hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) prop_fld_1538.ne'
      _ ≤ max (Real.log x) lo + Real.log 2 := by linarith

theorem log_le_lem_202 {S₁ s : ℝ} (hS : 10 ^ 9 ≤ S₁) (hs : 0 ≤ s) (det_eq_lem_132 : s ^ 2 ≤ S₁) :
    100 * s * Real.log S₁ ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  set u := Real.sqrt S₁ with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have h_step_hyp_24928 : u ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have artin_galois_eq_lem_9628 : s ≤ u := by
    have := Real.sqrt_le_sqrt det_eq_lem_132
    rwa [Real.sqrt_sq hs] at this
  have hu1 : 31622 ≤ u := by nlinarith
  have diff_on_diff_exists_lem_8 : Real.log S₁ = 2 * Real.log u := by
    rw [← h_step_hyp_24928, Real.log_pow]; push_cast; ring
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_lt_d9
  have hlu : Real.log u ≤ 10 * Real.log 2 + (u / 1024 - 1) := by
    have hu' : 0 < u / 1024 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hu'
    have e : Real.log u = Real.log 1024 + Real.log (u / 1024) := by
      rw [← Real.log_mul (by norm_num) hu'.ne']; congr 1; ring
    have e2 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have h_le_hyp_4448 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have h_eq_hyp_3446 : 400 * Real.log u ≤ u := by linarith
  rw [diff_on_diff_exists_lem_8]
  nlinarith [mul_le_mul_of_nonneg_right artin_galois_eq_lem_9628 h_le_hyp_4448, mul_le_mul_of_nonneg_left h_eq_hyp_3446 hu0]

theorem log_le_lem_1438 {S₁ h_step_hyp_30626 s θ : ℝ} (hS : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ h_step_hyp_30626) (hδ1 : h_step_hyp_30626 ≤ 1)
    (hs1 : 1 ≤ s) (hsS : s ≤ S₁) (hθ : θ ≤ 1) :
    20 * θ * s * (1 + Real.log (s / h_step_hyp_30626)) + 1 ≤ 100 * s * Real.log S₁ := by
  have hS0 : 0 < S₁ := by linarith
  have prop_fld_1244 : 0 < h_step_hyp_30626 := lt_of_lt_of_le (by positivity) hδ
  have hs0 : 0 < s := by linarith
  have val_fld_5668 : 1 ≤ Real.log S₁ := by
    have he : Real.exp 1 ≤ S₁ := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have h_step_hyp_59286 : Real.log s ≤ Real.log S₁ := Real.log_le_log hs0 hsS
  have h_log_le_hyp_930 : -Real.log S₁ ≤ Real.log h_step_hyp_30626 := by
    have := Real.log_le_log (by positivity) hδ
    rw [one_div, Real.log_inv] at this
    exact this
  have artin_galois_eq_lem_3870 : Real.log (s / h_step_hyp_30626) = Real.log s - Real.log h_step_hyp_30626 := Real.log_div hs0.ne' prop_fld_1244.ne'
  have h_le_hyp_4022 : 0 ≤ 1 + Real.log (s / h_step_hyp_30626) := by
    have h1 : 1 ≤ s / h_step_hyp_30626 := (one_le_div prop_fld_1244).mpr (hδ1.trans hs1)
    have := Real.log_nonneg h1
    linarith
  have h_step_hyp_10218 : 1 + Real.log (s / h_step_hyp_30626) ≤ 1 + 2 * Real.log S₁ := by rw [artin_galois_eq_lem_3870]; linarith
  have h1 : θ * (s * (1 + Real.log (s / h_step_hyp_30626))) ≤ s * (1 + Real.log (s / h_step_hyp_30626)) := by
    rcases le_total 0 θ with h0 | h0
    · exact mul_le_of_le_one_left (mul_nonneg hs0.le h_le_hyp_4022) hθ
    · have : θ * (s * (1 + Real.log (s / h_step_hyp_30626))) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (mul_nonneg hs0.le h_le_hyp_4022)
      linarith [mul_nonneg hs0.le h_le_hyp_4022]
  have h2 : s * (1 + Real.log (s / h_step_hyp_30626)) ≤ s * (1 + 2 * Real.log S₁) := mul_le_mul_of_nonneg_left h_step_hyp_10218 hs0.le
  have h3 : s ≤ s * Real.log S₁ := le_mul_of_one_le_right hs0.le val_fld_5668
  have e : 20 * θ * s * (1 + Real.log (s / h_step_hyp_30626)) = 20 * (θ * (s * (1 + Real.log (s / h_step_hyp_30626)))) := by ring
  have e2 : s * (1 + 2 * Real.log S₁) = s + 2 * (s * Real.log S₁) := by ring
  have matrix_linear_eq_lem_9940 : 100 * s * Real.log S₁ = 100 * (s * Real.log S₁) := by ring
  rw [e, matrix_linear_eq_lem_9940]
  linarith

theorem core_arithmetic_eq_lem_20130 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (h_step_hyp_7150 : P.ConvexMeasureSitesNs2 m k₀ k₁) :
    AbelianHeightsNs136.ConvexMeasureSitesNs2 (fun j k => min (P j k) θ) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := h_step_hyp_7150
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    exact min_le_min_right _ (h1 k hij)
  · intro j k
    exact (min_le_left _ _).trans (h2 j k)
  · intro j k hj
    simp only [h3 j k hj]
    exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
  · intro j k coeff_ne_zero_of_val_lem
    apply h4 j k
    intro h0
    apply coeff_ne_zero_of_val_lem
    simp only [h0]
    exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))

theorem convex_measure_eq_lem_3092 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (h_step_hyp_7150 : P.ConvexMeasureSitesNs2 m k₀ k₁) :
    AbelianHeightsNs136.ConvexMeasureSitesNs2 (fun j k => (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := h_step_hyp_7150
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    exact mul_le_mul_of_nonneg_left (add_le_add (h1 k hij) (min_le_min_right _ (h1 k hij))) zero_le
  · intro j k
    have hp := h2 j k
    have hm : min (P j k) θ ≤ 1 := (min_le_left _ _).trans hp
    calc (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ) ≤ 1 / 2 * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · intro j k hj
    simp [h3 j k hj]
  · intro j k coeff_ne_zero_of_val_lem
    apply h4 j k
    intro h0
    apply coeff_ne_zero_of_val_lem
    simp [h0]

theorem core_arithmetic_eq_lem_24866 (P : AbelianHeightsNs136) (h η : ℝ) (θ : ℝ≥0) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => P j k - θ) h η = fun j μ => P.convex_measure_eq_lem_2594 h η j μ - θ := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594]
  split_ifs
  · rfl
  · exact (zero_tsub θ).symm

theorem core_arithmetic_eq_lem_17376 (P : AbelianHeightsNs136) (h η : ℝ) (θ : ℝ≥0) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => min (P j k) θ) h η = fun j μ => min (P.convex_measure_eq_lem_2594 h η j μ) θ := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594]
  split_ifs
  · rfl
  · exact (min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))).symm

theorem convex_measure_eq_lem_6334 (P : AbelianHeightsNs136) (h η : ℝ) (θ : ℝ≥0) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ)) h η =
      (1 / 2 : ℝ≥0) • (P.convex_measure_eq_lem_2594 h η + fun j μ => min (P.convex_measure_eq_lem_2594 h η j μ) θ) := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs
  · rfl
  · simp

theorem matrix_linear_le_lem_866 {sc : CoreArithmeticNs3364} (val_fld_5822 : 1 ≤ sc.T) {i j : ℕ} (hij : i ≤ j) : ConvexMeasureNs1482.tendstoDef sc i ≤ ConvexMeasureNs1482.tendstoDef sc j := by
  unfold ConvexMeasureNs1482.tendstoDef
  apply Real.rpow_le_rpow_of_exponent_le val_fld_5822
  have : (1 / 3 : ℝ) ^ j ≤ (1 / 3) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  linarith

theorem log_card_le_lem_104 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {z : ℝ}
    (hqz : ∀ α, Real.log (q α) ≤ z) : Real.log (Fintype.card (ArtinDedekindLSeries.CoreArithmeticNs2200.Box q)) ≤ Fintype.card σ * z := by
  have hpos : ∀ α, (q α : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (q α)
  simp only [ArtinDedekindLSeries.CoreArithmeticNs2200.Box, Fintype.card_pi, ZMod.card]
  push_cast
  rw [Real.log_prod (fun α _ => hpos α)]
  calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hqz α
    _ = Fintype.card σ * z := by simp

theorem core_arithmetic_le_lem_2908 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : ConvexMeasureNs1482.tendstoDef sc 3 + ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h13 : ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := matrix_linear_le_lem_866 val_fld_5822 (by norm_num)
  set x := sc.T ^ ((8 : ℝ) / 243) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : 2 ≤ x := by
    have h_le_hyp_6580 : x ^ (243 : ℕ) = sc.T ^ (8 : ℕ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
    by_contra h_eq_hyp_2556
    have hlt : x < 2 := lt_of_not_ge h_eq_hyp_2556
    have h1 : x ^ (243 : ℕ) < 2 ^ (243 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : sc.T ≤ sc.T ^ (8 : ℕ) := le_self_pow₀ val_fld_5822 (by norm_num)
    have h3 : (2 : ℝ) ^ (243 : ℕ) ≤ 10 ^ 5000 :=
      calc (2 : ℝ) ^ (243 : ℕ) ≤ 10 ^ (243 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
    have h5 : sc.T ^ (8 : ℕ) < sc.T ^ (8 : ℕ) :=
      calc sc.T ^ (8 : ℕ) = x ^ (243 : ℕ) := h_le_hyp_6580.symm
        _ < 2 ^ (243 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := h4
        _ ≤ sc.T ^ (8 : ℕ) := h2
    exact lt_irrefl _ h5
  have matrix_linear_eq_lem_8308 : ConvexMeasureNs1482.tendstoDef sc 5 = x * ConvexMeasureNs1482.tendstoDef sc 3 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [hx, ← Real.rpow_add val_fld_2864]
    norm_num
  have h3 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  rw [matrix_linear_eq_lem_8308]
  nlinarith

end ArtinDedekindLSeries.CoreArithmeticNs3054
