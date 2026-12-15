module

public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs492CoreArithmetic3014

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs1014

open AnalyticZeroFree

theorem combinatorics_graph_eq_lem_2410 {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (a : ℝ) (ha : a = (k : ℝ) / 10 ^ 5) :
    T ^ a = (T ^ (1 / 10 ^ 5 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT, ha]
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem log_card_le_lem_164 : ∀ c' : ℕ, ∃ h_step_hyp_17068 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_step_hyp_47426 Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [Nonempty σ] {e ex N : ℕ}
      {D o ε Λ : ℝ} {W : σ → ℝ},
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (2 * Fintype.card σ) → 0 ≤ D → D ≤ h * Θ → 0 ≤ o →
    o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 / 2 → 0 ≤ Λ → Λ ≤ Θ → ex ≤ e →
    3 * sc.n * Real.log sc.Y ≤ ex * Real.log 2 → (e : ℝ) * Real.log 2 ≤ h_step_hyp_47426 → Θ ^ 25 ≤ N →
    (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (∀ i, 0 ≤ W i ∧ W i ≤ sc.n) →
    h_step_hyp_47426 ≤ sc.T / 4 ∧ (5 * sc.n : ℝ) * Real.log 2 ≤ sc.T / 4 ∧ 100 ≤ (e : ℝ) * Real.log 2 ∧ sc.n * Real.log sc.Y ≤ e * Real.log 2 ∧
      Θ ^ 20 ≤ N ∧ (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) ∧
      (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ ((2 ^ (5 * sc.n) : ℕ) : ℝ) ∧
      ((2 ^ (5 * sc.n) : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ ((2 ^ e : ℕ) : ℝ) ∧
      1 ≤ Θ ^ 3 * Real.sqrt N ∧ Θ ^ 3 * Real.sqrt N ≤ sc.T ∧ N * D + h ≤ h * sc.T ∧
      Real.sqrt N * o + 1 / sc.T ≤ (Θ ^ 10)⁻¹ ∧ ε + η ≤ 1 ∧ 1 ≤ h * sc.T ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧
      (N * D + h) - N * ∑ i, h * W i *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) ≤
        h * sc.T ^ 2 / 10 ^ 9 ∧
      2 * N * ∑ _i : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      N * Λ + 2 * Θ ^ 10 ≤ Θ ^ 11 * N ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * Real.log sc.T +
          sc.T⁻¹ ≤ Θ ^ 13 * Real.sqrt N ∧
      (N * D + h) - N * ∑ i, h * W i *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) +
        sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤
        N * (D - h * (∑ i, W i) * e * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2) ∧
      (Real.sqrt N * o + 1 / sc.T) + 2 / sc.T + 2 * sc.T⁻¹ ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) := by
  intro c'
  obtain ⟨h_step_hyp_17068, hce⟩ := core_arithmetic_le_lem_4942 20
  refine ⟨h_step_hyp_17068, 20, 1000, by norm_num, fun ce h_le_hyp_2610 => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hce ce h_le_hyp_2610
  refine ⟨max c₁ (2 * c' + 1), ?_⟩
  intro B x h_step_hyp_47426 Θ sc h η σ _ _ e ex N D o ε Λ W hx hS hD0 h_prod_le_hyp_10 h_le_hyp_1724 hole hε0 h_le_hyp_10118 h_le_hyp_6862 h_le_hyp_6234 hex h_le_hyp_15186 he h_le_hyp_13366 h_step_hyp_44056 hW
  obtain ⟨-, -, h_eq_hyp_1070, h_step_hyp_57794, h_le_hyp_11400, -, -, -, h_step_hyp_1646, h_lt_hyp_1882⟩ :=
    hc₁ hx (hS.mono hx (le_max_left _ _) le_rfl le_rfl)
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := h_lt_hyp_1728.le
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans h_lt_hyp_1882
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < h := by linarith
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_4684 : (100 : ℝ) ≤ h_step_hyp_47426 := hS.prop_fld_1494
  have h_le_hyp_1522 : h_step_hyp_47426 ≤ Θ := hS.prop_fld_430
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hS.step.prop_fld_2204
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := by linarith
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ Fintype.card σ := by linarith
  have h_step_hyp_24474 : 2 * (Fintype.card σ : ℝ) ≤ Θ := by
    have := hS.step.names
    push_cast at this
    linarith
  have h_lt_hyp_1032 : 0 < η := hS.val_fld_6058
  have h_le_hyp_6070 : η ≤ 1 / 10000 := hS.step.convex_measure_le_lem_2342
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_log_hyp_176 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul infPlaceFinPlaceDiscrDef.ne' h_lt_hyp_1728.ne'
  have h_ne_zero_hyp_1346 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_step_hyp_2940 : 0 ≤ Real.log h := Real.log_nonneg h_step_hyp_26740
  have h_step_hyp_6868 : Real.log (h * sc.T) ≤ h_step_hyp_47426 := hS.hT
  have polynomial_rings_eq_lem_496 : 0 ≤ Real.log (h * sc.T) := by rw [h_log_hyp_176]; linarith
  have hc : (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n := by
    have h2 : (2 * (c' : ℝ) + 1) ≤ ((max c₁ (2 * c' + 1) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right c₁ (2 * c' + 1)
    exact (mul_le_mul_of_nonneg_right h2 polynomial_rings_eq_lem_496).trans hS.log_le_fld_56
  have h_ne_zero_hyp_2068 : 0 ≤ (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) := mul_nonneg (by positivity) polynomial_rings_eq_lem_496
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = sc.T ^ (1 / 10 ^ 5 : ℝ) := ⟨_, rfl⟩
  rw [← hq] at h_step_hyp_1646
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (k : ℕ) (a : ℝ), a = (k : ℝ) / 10 ^ 5 → sc.T ^ a = q ^ k := fun k a ha => by
    rw [hq]; exact combinatorics_graph_eq_lem_2410 val_fld_2864 k a ha
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := by rw [hq]; exact Real.rpow_nonneg val_fld_2864 _
  have h_step_hyp_6192 : sc.T = q ^ 100000 := by
    rw [← deriv_coeff_nat_deg_le_lem_6 100000 1 (by norm_num), Real.rpow_one]
  have h_lt_hyp_792 : (10 : ℝ) ^ 40 ≤ q := by
    calc (10 : ℝ) ^ 40 = 100 ^ 20 := by norm_num
      _ ≤ Θ ^ 20 := pow_le_pow_left₀ (by norm_num) h_le_hyp_4388 20
      _ ≤ q := h_step_hyp_1646
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := le_trans (by norm_num) h_lt_hyp_792
  have h_mem_hyp_2086 : (0 : ℝ) < q := by linarith
  have h_le_hyp_4208 : ∀ i j : ℕ, i ≤ j → q ^ i ≤ q ^ j := fun i j hij => pow_le_pow_right₀ polynomial_rings_eq_lem_774 hij
  have h_le_hyp_718 : ∀ i j : ℕ, i ≤ j → Θ ^ i ≤ Θ ^ j := fun i j hij => pow_le_pow_right₀ h_le_hyp_10286 hij
  have h_step_hyp_43328 : q ≤ sc.T := by rw [h_step_hyp_6192]; exact le_self_pow₀ polynomial_rings_eq_lem_774 (by norm_num)
  have h_step_hyp_35170 : ∀ i : ℕ, i ≤ 20 → Θ ^ i ≤ q := fun i hi => (h_le_hyp_718 i 20 hi).trans h_step_hyp_1646
  have h_le_hyp_4904 : Θ ≤ q := by simpa using h_step_hyp_35170 1 (by norm_num)
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ h_le_hyp_10286).trans h_le_hyp_13366
  have h_dvd_hyp_224 : (N : ℝ) ≤ q ^ 50 := h_step_hyp_44056.trans (le_of_eq (deriv_coeff_nat_deg_le_lem_6 50 (1 / 2000) (by norm_num)))
  have h_le_hyp_12578 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have h_sqrt_le_hyp_74 : (1 : ℝ) ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN1
  have h_sqrt_le_hyp_104 : Real.sqrt N ≤ q ^ 25 := by
    calc Real.sqrt N ≤ Real.sqrt ((q ^ 25) ^ 2) := Real.sqrt_le_sqrt (by convert h_dvd_hyp_224 using 1; ring)
      _ = q ^ 25 := Real.sqrt_sq (pow_nonneg polynomial_rings_eq_lem_1442 _)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  have h_log_eq_hyp_10 := Real.log_two_lt_d9
  have hTY : sc.T ≤ sc.Y := h_eq_hyp_1070.trans (h_step_hyp_57794.trans h_le_hyp_11400)
  have hY : (2 : ℝ) ^ 25 ≤ sc.Y := by
    have : (2 : ℝ) ^ 25 ≤ q := le_trans (by norm_num) h_lt_hyp_792
    linarith
  have h_eq_hyp_1020 : 25 * Real.log 2 ≤ Real.log sc.Y := by
    have := Real.log_le_log (by norm_num) hY
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have h_log_le_hyp_694 : (sc.n : ℝ) * Real.log sc.Y ≤ h_step_hyp_47426 := hS.coreArithmeticDef_1150
  have h_log_le_hyp_592 : (sc.n : ℝ) * (25 * Real.log 2) ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_eq_hyp_1020 core_arithmetic_le_lem_1142
  have h_le_hyp_1174 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log sc.Y by linarith) core_arithmetic_le_lem_1142
    linarith
  have h_log_le_hyp_996 : (ex : ℝ) * Real.log 2 ≤ e * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hex) (by linarith)
  have hE : (100 : ℝ) ≤ e * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hn2 (show (0 : ℝ) ≤ Real.log 2 by linarith)
    linarith
  have h_step_hyp_4904 : (0 : ℝ) ≤ e * Real.log 2 := by linarith
  have h_log_le_hyp_640 : (e : ℝ) * Real.log 2 ≤ Θ := he.trans h_le_hyp_1522
  have h_log_le_hyp_1190 : (75 * sc.n : ℝ) * Real.log 2 ≤ e * Real.log 2 := by linarith
  have h7 : 7 * sc.n ≤ e := by
    have : (75 * sc.n : ℝ) ≤ e := le_of_mul_le_mul_right h_log_le_hyp_1190 (by linarith)
    have : (7 * sc.n : ℝ) ≤ e := by linarith
    exact_mod_cast this
  have h_step_hyp_42288 : η * ((e : ℝ) * Real.log 2) ^ 2 ≤ 1 := by
    have val_fld_128 := hS.prop_fld_1322
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast] at val_fld_128
    have val_fld_1674 : ((e : ℝ) * Real.log 2) ^ 2 ≤ h_step_hyp_47426 ^ 20 :=
      (pow_le_pow_left₀ h_step_hyp_4904 he 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
    calc η * ((e : ℝ) * Real.log 2) ^ 2 ≤ (h_step_hyp_47426 ^ 20)⁻¹ * h_step_hyp_47426 ^ 20 :=
          mul_le_mul val_fld_128 val_fld_1674 (sq_nonneg _) (inv_nonneg.2 (pow_nonneg (by linarith) _))
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ (show (0 : ℝ) < h_step_hyp_47426 by linarith).ne')
  have h_log_le_hyp_1016 : Real.log sc.T ≤ Θ := by rw [h_log_hyp_176] at h_step_hyp_6868; linarith
  have h_le_hyp_13972 : 4 * Θ ≤ sc.T := by
    have : Θ ^ 2 ≤ q := h_step_hyp_35170 2 (by norm_num)
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ Θ by linarith) h_le_hyp_6660
    linarith
  have hsum : ∀ X : ℝ, ∑ i, h * W i * X = h * (∑ i, W i) * X := fun X => by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h_sum_le_hyp_140 : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun i _ => (hW i).1
  have h_sum_le_hyp_88 : ∑ i, W i ≤ (Fintype.card σ : ℝ) * sc.n := by
    calc ∑ i, W i ≤ ∑ _i : σ, (sc.n : ℝ) := Finset.sum_le_sum fun i _ => (hW i).2
      _ = (Fintype.card σ : ℝ) * sc.n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : Real.log ((2 : ℝ) ^ (5 * sc.n)) = 5 * sc.n * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have h_log_hyp_526 : 5 * (sc.n : ℝ) * Real.log 2 + (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ 5 * sc.n := by
    have := mul_le_mul_of_nonneg_left h_log_eq_hyp_10.le core_arithmetic_le_lem_1142
    linarith
  have hQ : (N : ℝ) * h * ((∑ i, W i) * (5 * (sc.n : ℝ) * Real.log 2 + (2 * (c' : ℝ) + 1) * Real.log (h * sc.T))) ≤
      (N : ℝ) * h * (((Fintype.card σ : ℝ) * sc.n) * (5 * sc.n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h_sum_le_hyp_88 h_log_hyp_526 (add_nonneg (mul_nonneg (by positivity) (by linarith)) h_ne_zero_hyp_2068)
      (by positivity)) (mul_nonneg val_fld_4070 infPlaceFinPlaceDiscrDef.le)
  have hcard : (((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ) ≤ Θ * N := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) val_fld_4070
  have h_supp_hyp_8 : Real.sqrt Θ ≤ Θ / 10 := by
    rw [show Θ / 10 = Real.sqrt ((Θ / 10) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    have h_le_hyp_11280 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_le_hyp_4388 h_le_hyp_6660
    exact Real.sqrt_le_sqrt (by rw [div_pow, show (10 : ℝ) ^ 2 = 100 by norm_num]; linarith)
  have h_le_hyp_15132 : Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) ≤ Θ / 10 * Real.sqrt N := by
    calc Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) ≤ Real.sqrt (Θ * N) := Real.sqrt_le_sqrt hcard
      _ = Real.sqrt Θ * Real.sqrt N := Real.sqrt_mul h_le_hyp_6660 _
      _ ≤ Θ / 10 * Real.sqrt N := mul_le_mul_of_nonneg_right h_supp_hyp_8 h_le_hyp_12578
  have hX : Θ ^ 11 * Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) * Real.log sc.T ≤
      Θ ^ 13 * Real.sqrt N / 10 := by
    calc Θ ^ 11 * Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) * Real.log sc.T
        ≤ Θ ^ 11 * (Θ / 10 * Real.sqrt N) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_le_hyp_15132 (pow_nonneg h_le_hyp_6660 _)) h_log_le_hyp_1016 h_ne_zero_hyp_1346
            (mul_nonneg (pow_nonneg h_le_hyp_6660 _) (mul_nonneg (by linarith) h_le_hyp_12578))
      _ = Θ ^ 13 * Real.sqrt N / 10 := by ring
  have h_le_hyp_8494 : 0 ≤ Θ ^ 13 * Real.sqrt N := mul_nonneg (pow_nonneg h_le_hyp_6660 _) h_le_hyp_12578
  have h_step_hyp_40666 : 20 * (Θ ^ 3 * Real.sqrt N) ≤ Θ ^ 13 * Real.sqrt N := by
    have h_le_hyp_11598 : (20 : ℝ) ≤ Θ ^ 10 := by
      have := h_le_hyp_718 1 10 (by norm_num); simp only [pow_one] at this; linarith
    have := mul_le_mul_of_nonneg_right h_le_hyp_11598 (mul_nonneg (pow_nonneg h_le_hyp_6660 3) h_le_hyp_12578)
    linarith
  have h_sqrt_le_hyp_106 : Θ ^ 13 * Real.sqrt N ≤ q * q ^ 25 := mul_le_mul (h_step_hyp_35170 13 (by norm_num)) h_sqrt_le_hyp_104 h_le_hyp_12578 polynomial_rings_eq_lem_1442
  have h_mem_hyp_1354 : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h := by
    have hl : Real.log (h * sc.T ^ 2) ≤ sc.T := by
      rw [Real.log_mul infPlaceFinPlaceDiscrDef.ne' (pow_pos h_lt_hyp_1728 2).ne', Real.log_pow]
      push_cast
      rw [h_log_hyp_176] at h_step_hyp_6868
      linarith
    calc sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 6 * sc.T := mul_le_mul_of_nonneg_left hl (pow_nonneg val_fld_2864 6)
      _ = sc.T ^ 7 := by ring
      _ ≤ sc.T ^ 20 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      _ ≤ h := h_lt_hyp_1882
  refine ⟨?_, ?_, hE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    have := mul_le_mul_of_nonneg_left (show 5 * Real.log 2 ≤ Real.log sc.Y by linarith) core_arithmetic_le_lem_1142
    linarith
  ·
    have : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg core_arithmetic_le_lem_1142 (by linarith)
    linarith
  ·
    exact (h_le_hyp_718 20 25 (by norm_num)).trans h_le_hyp_13366
  ·
    rw [deriv_coeff_nat_deg_le_lem_6 10000 (1 / 10) (by norm_num)]
    exact h_dvd_hyp_224.trans (h_le_hyp_4208 50 10000 (by norm_num))
  ·
    have h_step_hyp_26376 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [h_log_hyp_176]; linarith
    have diff_on_diff_exists_lem_8 : (c' : ℝ) * Real.log sc.T ≤ sc.n * 1 := by
      have : (c' : ℝ) ≤ 2 * c' + 1 := by linarith [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]
      have := mul_le_mul this h_step_hyp_26376 h_ne_zero_hyp_1346 (by positivity)
      linarith
    have h_mem_hyp_1064 : sc.T ^ c' ≤ Real.exp 1 ^ sc.n := by
      rw [← Real.log_le_log_iff (pow_pos h_lt_hyp_1728 _) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
      exact diff_on_diff_exists_lem_8
    have he1 : Real.exp 1 ≤ 32 / 5 := by linarith [Real.exp_one_lt_d9]
    push_cast
    calc (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ 5 ^ sc.n * (32 / 5) ^ sc.n :=
          mul_le_mul_of_nonneg_left (h_mem_hyp_1064.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he1 _)) (by positivity)
      _ = 2 ^ (5 * sc.n) := by rw [← mul_pow, pow_mul]; norm_num
  ·
    have diff_on_diff_exists_lem_8 : ((2 * c' : ℕ) : ℝ) * Real.log (h * sc.T) ≤ sc.n * 1 := by
      push_cast
      linarith
    have h_mem_hyp_1064 : (h * sc.T) ^ (2 * c') ≤ Real.exp 1 ^ sc.n := by
      rw [← Real.log_le_log_iff (pow_pos (mul_pos infPlaceFinPlaceDiscrDef h_lt_hyp_1728) _) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_exp]
      exact diff_on_diff_exists_lem_8
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    push_cast
    calc (2 : ℝ) ^ (5 * sc.n) * (h * sc.T) ^ (2 * c') ≤ 2 ^ (5 * sc.n) * 4 ^ sc.n :=
          mul_le_mul_of_nonneg_left (h_mem_hyp_1064.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he1 _)) (by positivity)
      _ = 2 ^ (7 * sc.n) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) h7
  ·
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_hyp_10286) h_sqrt_le_hyp_74
  ·
    calc Θ ^ 3 * Real.sqrt N ≤ q * q ^ 25 := mul_le_mul (h_step_hyp_35170 3 (by norm_num)) h_sqrt_le_hyp_104 h_le_hyp_12578 polynomial_rings_eq_lem_1442
      _ = q ^ 26 := by ring
      _ ≤ sc.T := by rw [h_step_hyp_6192]; exact h_le_hyp_4208 26 100000 (by norm_num)
  ·
    have hD' : D ≤ h * q := h_prod_le_hyp_10.trans (mul_le_mul_of_nonneg_left h_le_hyp_4904 infPlaceFinPlaceDiscrDef.le)
    have h_eq_hyp_3928 : (N : ℝ) * D ≤ q ^ 50 * (h * q) := mul_le_mul h_dvd_hyp_224 hD' hD0 (pow_nonneg polynomial_rings_eq_lem_1442 _)
    have h_le_hyp_14014 : (1 : ℝ) ≤ q ^ 51 := one_le_pow₀ polynomial_rings_eq_lem_774
    have h_eq_hyp_8202 : 2 * q ^ 51 ≤ q ^ 100000 := by
      calc 2 * q ^ 51 ≤ q * q ^ 51 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg polynomial_rings_eq_lem_1442 _)
        _ = q ^ 52 := by ring
        _ ≤ q ^ 100000 := h_le_hyp_4208 52 100000 (by norm_num)
    rw [h_step_hyp_6192]
    calc (N : ℝ) * D + h ≤ q ^ 50 * (h * q) + h * q ^ 51 := add_le_add h_eq_hyp_3928 (le_mul_of_one_le_right infPlaceFinPlaceDiscrDef.le h_le_hyp_14014)
      _ = h * (2 * q ^ 51) := by ring
      _ ≤ h * q ^ 100000 := mul_le_mul_of_nonneg_left h_eq_hyp_8202 infPlaceFinPlaceDiscrDef.le
  ·
    have ho' : o ≤ (q ^ 50000)⁻¹ := hole.trans (le_of_eq (by rw [Real.rpow_neg val_fld_2864, deriv_coeff_nat_deg_le_lem_6 50000 (1 / 2) (by norm_num)]))
    have hA1 : q ^ 25 * (q ^ 50000)⁻¹ ≤ (2 * q)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos h_mem_hyp_2086 _) (by linarith)]
      calc q ^ 25 * (2 * q) = 2 * q ^ 26 := by ring
        _ ≤ q * q ^ 26 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg polynomial_rings_eq_lem_1442 _)
        _ = q ^ 27 := by ring
        _ ≤ 1 * q ^ 50000 := by rw [one_mul]; exact h_le_hyp_4208 27 50000 (by norm_num)
    have hB1 : (q ^ 100000)⁻¹ ≤ (2 * q)⁻¹ := inv_anti₀ (by linarith) (by
      calc 2 * q ≤ q * q := mul_le_mul_of_nonneg_right (by linarith) polynomial_rings_eq_lem_1442
        _ = q ^ 2 := by ring
        _ ≤ q ^ 100000 := h_le_hyp_4208 2 100000 (by norm_num))
    have hso : Real.sqrt N * o ≤ q ^ 25 * (q ^ 50000)⁻¹ := mul_le_mul h_sqrt_le_hyp_104 ho' h_le_hyp_1724 (pow_nonneg polynomial_rings_eq_lem_1442 _)
    have h_exp_le_hyp_150 : (2 * q)⁻¹ + (2 * q)⁻¹ = q⁻¹ := by
      rw [← two_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    have h_le_hyp_11728 : q⁻¹ ≤ (Θ ^ 10)⁻¹ := inv_anti₀ (pow_pos (by linarith) _) (h_step_hyp_35170 10 (by norm_num))
    rw [one_div, h_step_hyp_6192]
    linarith
  ·
    linarith
  ·
    exact one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  ·
    rw [Fintype.card_sum]
    have h3 : 3 * (q * q ^ 25) ≤ sc.T := by
      rw [h_step_hyp_6192]
      calc 3 * (q * q ^ 25) ≤ q * (q * q ^ 25) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg polynomial_rings_eq_lem_1442 (pow_nonneg polynomial_rings_eq_lem_1442 _))
        _ = q ^ 27 := by ring
        _ ≤ q ^ 100000 := h_le_hyp_4208 27 100000 (by norm_num)
    linarith
  ·
    have h_le_hyp_12648 : (N : ℝ) * Θ ^ 4 ≤ q ^ 51 := by
      have := mul_le_mul h_dvd_hyp_224 (h_step_hyp_35170 4 (by norm_num)) (pow_nonneg h_le_hyp_6660 _) (pow_nonneg polynomial_rings_eq_lem_1442 _)
      calc (N : ℝ) * Θ ^ 4 ≤ q ^ 50 * q := this
        _ = q ^ 51 := by ring
    have h_le_hyp_14124 : (10 : ℝ) ^ 11 * q ^ 51 ≤ sc.T ^ 2 := by
      rw [h_step_hyp_6192]
      calc (10 : ℝ) ^ 11 * q ^ 51 ≤ q * q ^ 51 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) h_lt_hyp_792) (pow_nonneg polynomial_rings_eq_lem_1442 _)
        _ = q ^ 52 := by ring
        _ ≤ (q ^ 100000) ^ 2 := by rw [← pow_mul]; exact h_le_hyp_4208 _ _ (by norm_num)
    rw [hsum, Fintype.card_sum]
    push_cast
    rw [hA]
    exact CoreArithmeticNs492.core_arithmetic_prop_lem_3014 hN1 infPlaceFinPlaceDiscrDef h_prod_le_hyp_10 h_le_hyp_10286 core_arithmetic_exists_lem_758 h_step_hyp_24474 core_arithmetic_le_lem_1142 h_le_hyp_1174 h_sum_le_hyp_140 hE h_log_le_hyp_640 hε0 h_le_hyp_10118 h_lt_hyp_1032.le h_le_hyp_6070 hQ h_le_hyp_12648 h_le_hyp_14124
  ·
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, deriv_coeff_nat_deg_le_lem_6 100 (1 / 1000) (by norm_num)]
    push_cast
    rw [Real.log_pow]
    have h_le_hyp_464 : (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ q :=
      (mul_le_mul (by linarith) h_log_le_hyp_640 h_step_hyp_4904 h_le_hyp_6660).trans (by simpa [sq] using h_step_hyp_35170 2 (by norm_num))
    have h_le_hyp_9864 : (N : ℝ) * ((Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2)) ≤ q ^ 50 * q :=
      mul_le_mul h_dvd_hyp_224 h_le_hyp_464 (mul_nonneg core_arithmetic_exists_lem_758 h_step_hyp_4904) (pow_nonneg polynomial_rings_eq_lem_1442 _)
    have h_eq_hyp_8202 : 2 * (q ^ 50 * q) ≤ q ^ 100 := by
      calc 2 * (q ^ 50 * q) ≤ q * (q ^ 50 * q) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg polynomial_rings_eq_lem_1442 _) polynomial_rings_eq_lem_1442)
        _ = q ^ 52 := by ring
        _ ≤ q ^ 100 := h_le_hyp_4208 52 100 (by norm_num)
    linarith
  ·
    have g1 : (N : ℝ) * Λ ≤ N * Θ := mul_le_mul_of_nonneg_left h_le_hyp_6234 val_fld_4070
    have g2 : 2 * Θ ^ 10 ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_le_hyp_6660 _)
    have coreArithmeticDef_2204 : Θ ^ 11 ≤ Θ ^ 25 := h_le_hyp_718 11 25 (by norm_num)
    have artin_galois_eq_lem_10278 : (N : ℝ) ≤ N * Θ := le_mul_of_one_le_right val_fld_4070 h_le_hyp_10286
    have artin_galois_eq_lem_1364 : 2 * Θ ≤ Θ ^ 11 := by
      have : Θ ^ 2 ≤ Θ ^ 11 := h_le_hyp_718 2 11 (by norm_num)
      have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Θ by linarith) h_le_hyp_6660
      linarith
    have artin_galois_eq_lem_4184 : (N : ℝ) * (2 * Θ) ≤ N * Θ ^ 11 := mul_le_mul_of_nonneg_left artin_galois_eq_lem_1364 val_fld_4070
    have matrix_linear_eq_lem_266 : Θ * Θ ^ 10 = Θ ^ 11 := by ring
    linarith
  ·
    rw [Fintype.card_sum]
    have hTi : sc.T⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos val_fld_5822
    have h_le_hyp_8956 : Θ ≤ Θ ^ 13 := by simpa using h_le_hyp_718 1 13 (by norm_num)
    have h_step_hyp_55768 : Θ ^ 13 ≤ Θ ^ 13 * Real.sqrt N := le_mul_of_one_le_right (pow_nonneg h_le_hyp_6660 _) h_sqrt_le_hyp_74
    linarith
  ·
    rw [hsum, Fintype.card_sum]
    push_cast
    rw [hA]
    exact CoreArithmeticNs492.core_arithmetic_le_lem_136 hN1 infPlaceFinPlaceDiscrDef schemes_curves_mem_lem_272 (by linarith) hε0 hE h_step_hyp_42288 hQ h_mem_hyp_1354
  ·
    rw [Real.rpow_neg val_fld_2864, deriv_coeff_nat_deg_le_lem_6 90000 (9 / 10) (by norm_num), one_div, div_eq_mul_inv]
    have h5 : 5 * (q ^ 100000)⁻¹ ≤ (q ^ 90000)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos h_mem_hyp_2086 _) (pow_pos h_mem_hyp_2086 _)]
      calc 5 * q ^ 90000 ≤ q * q ^ 90000 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg polynomial_rings_eq_lem_1442 _)
        _ = q ^ 90001 := by ring
        _ ≤ 1 * q ^ 100000 := by rw [one_mul]; exact h_le_hyp_4208 _ _ (by norm_num)
    have hTi : sc.T⁻¹ = (q ^ 100000)⁻¹ := by rw [h_step_hyp_6192]
    linarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs1014
