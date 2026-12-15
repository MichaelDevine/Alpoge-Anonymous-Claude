module
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1328ConvexMeasure414
public import Proofs.CoreArithmetic.ConvexMeasureNs1328SqrtLeAbs
public import Proofs.ConvexMeasure.CoreArithmeticNs2200LemmasConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2200LogExpLe
public import Proofs.CoreArithmetic.CoreArithmeticNs130LogLe418

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs2028
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.ConvexMeasureNs1532 ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs1328

def IsExpAbsExistsPred6 : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS IsZmodLePred10 : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ IsZmodLePred10 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : CombinatoricsGraphNs232) (sc sc' : CoreArithmeticNs3364) (h : ℝ) (k₀ : ℤ), ConvexMeasureNs30 IsZmodLePred10 B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → ConvexMeasureNs1482.IsTendstoEqPred20 sc' →
      LogStruct46 ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → IsLogLePred54 w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ artinGaloisDef_162 cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → ConvexMeasureNs1968 η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ artinGaloisDef_162 → (2 : ℝ) ^ artinGaloisDef_162 ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      logCardSumDef_2 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (convexMeasureDef_286 e₀ artinGaloisDef_162) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      ConvexMeasureStruct144 w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (convexMeasureDef_286 e₀ artinGaloisDef_162) E ρ o ε →
      ∃ D₁ R₁ o₁ ε₁ : ℝ, D₁ ≤ D ∧ R₁ ≤ R ∧ 0 ≤ ε₁ ∧
        o₁ + (ε₁ + (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) / Real.sqrt sc'.T) *
              Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) +
            2 * (Fintype.card (Fin N × Fin n × Fin M') : ℝ) / sc'.T ≤
          x ^ (-A) * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ∧
        Nonempty (AbelianHeightsNs16 w sc' (h * Real.exp (-(k₀ * η))) η
          (fun β : Fin N × Fin r × Fin M' => AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g β.1 k - β.2.1) (fun _ => q) D₁ R₁ o₁ ε₁)

set_option maxHeartbeats 800000 in
theorem convex_measure_eq_lem_3962 : IsExpAbsExistsPred6 := by
  obtain ⟨cd, h_step_hyp_35236⟩ := log_le_lem_1134
  obtain ⟨cr, hres⟩ := log_card_le_lem_160
  refine ⟨cd + cr + 10000, fun c₄ hc₄ A a₄ ce cS IsZmodLePred10 hce h_eq_hyp_6320 B => ⟨100 * (|B| + cd + cr + 100), ?_⟩⟩
  intro x hx η h_lt_hyp_1032 h_le_hyp_6070 n hn1 hnx w sc sc' h k₀ h_closed_hyp_32 hk₀ h_step_hyp_20524 hn' hT' hY' matrix_linear_eq_zero_lem_1192 h_step_hyp_17974 h_step_hyp_22452 hsup q _ norm_le_lem_540 hq3
    r N M' g e₀ artinGaloisDef_162 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_step_hyp_43736 hg diff_on_diff_exists_lem_8 h_step_hyp_13998 h_step_hyp_38894 h_step_hyp_4904 val_fld_2826 h_lt_hyp_894 h_le_hyp_10326 h_le_hyp_1724 h_le_hyp_1830 hε0 prop_fld_734
    hD hR st
  rw [← hT'] at diff_on_diff_exists_lem_8 h_step_hyp_13998 h_step_hyp_38894 h_le_hyp_1830
  have h_step_hyp_5246 : x ^ IsZmodLePred10 ≤ sc'.T := by rw [hT']; exact h_closed_hyp_32.artin_galois_le_lem_1846
  have h_step_hyp_14216 : (10 : ℝ) ^ 12 ≤ sc'.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h_step_hyp_17974.1
  have val_fld_5822 : (1 : ℝ) ≤ sc'.T := le_trans (by norm_num) h_step_hyp_14216
  have val_fld_2864 : (0 : ℝ) < sc'.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_le_hyp_3134 : 0 ≤ (k₀ : ℝ) * η := mul_nonneg (by exact_mod_cast hk₀) h_lt_hyp_1032.le
  have h_exp_le_hyp_80 : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h_le_hyp_1782 : 1 ≤ h * Real.exp (-(k₀ * η)) := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_22452.prop_fld_1688
  have h_log_height_le_hyp_16 : h * Real.exp (-(k₀ * η)) ≤ h := by
    have h_le_hyp_2020 : 0 < h := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith [Real.exp_pos (-(k₀ * η))]
    calc h * Real.exp (-(k₀ * η)) ≤ h * 1 := mul_le_mul_of_nonneg_left h_exp_le_hyp_80 h_le_hyp_2020.le
      _ = h := mul_one h
  generalize hH : h * Real.exp (-(k₀ * η)) = H at st h_step_hyp_22452 hsup hD h_log_height_le_hyp_16 h_le_hyp_1782
  have hB0 := abs_nonneg B
  have h_le_hyp_1804 : (0 : ℝ) ≤ cd := Nat.cast_nonneg _
  have h_le_hyp_5692 : (0 : ℝ) ≤ cr := Nat.cast_nonneg _
  have hx0 : 10000 + 100 * |B| + 100 * ((cd : ℝ) + cr) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have core_arithmetic_exists_lem_630 : ∀ k : ℕ, 100 * x ^ k ≤ x ^ k * x := fun k => by
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ x by linarith) (pow_nonneg hxpos.le k)
    linarith
  have h_step_hyp_48770 : 100 * |B| ≤ x := by linarith
  have h_step_hyp_33570 : 100 * ((cd : ℝ) + cr) ≤ x := by linarith
  have h_step_hyp_20156 : x ^ c₄ ≤ sc'.T := h_step_hyp_22452.artin_galois_le_lem_1846
  have hHT : sc'.T ^ c₄ ≤ H := h_step_hyp_22452.prop_fld_1688
  have h_log_le_hyp_1030 := ArtinDedekindLSeries.CoreArithmeticNs130.log_le_lem_418 h_step_hyp_22452 hxpos
  have h_le_hyp_1246 : (1 : ℝ) ≤ c₄ := by exact_mod_cast (by omega : 1 ≤ c₄)
  have h_step_hyp_31956 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have h_log_le_hyp_980 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_le_hyp_2872 : sc'.T ≤ H * sc'.T := le_mul_of_one_le_left val_fld_2864.le h_le_hyp_1782
  have h_le_hyp_9742 : 1 ≤ H * sc'.T := val_fld_5822.trans h_le_hyp_2872
  have h_log_le_hyp_1192 : 0 ≤ Real.log (H * sc'.T) := Real.log_nonneg h_le_hyp_9742
  have h_ne_zero_hyp_872 : B * Real.log x ≤ |B| * x :=
    (mul_le_mul_of_nonneg_right (le_abs_self B) h_log_le_hyp_980).trans (mul_le_mul_of_nonneg_left h_step_hyp_31956 hB0)
  have h_log_hyp_146 : Real.log (H * sc'.T) ≤ |B| * x := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_1246 h_log_le_hyp_1192
    linarith
  have h_log_le_hyp_196 : 0 ≤ Real.log sc'.T := Real.log_nonneg val_fld_5822
  have h_log_le_hyp_298 : Real.log sc'.T ≤ |B| * x := (Real.log_le_log val_fld_2864 h_le_hyp_2872).trans h_log_hyp_146
  have h_step_hyp_50380 : 30 * (|B| * x) ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show 30 * |B| ≤ x by linarith) hxpos.le
    linarith
  have h_le_hyp_11770 : sc'.T ^ 14 ≤ H := le_trans (pow_le_pow_right₀ val_fld_5822 (show 14 ≤ c₄ by omega)) hHT
  have h_ne_zero_hyp_738 : 10000 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) ≤ IsZmodLePred10 := le_trans (Nat.mul_le_mul (by omega) (by omega)) h_eq_hyp_6320
  have hu : x ^ (10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1)) ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    have := core_arithmetic_le_lem_3420 hx1 val_fld_2864 _ 1000 (by norm_num)
      (le_trans (pow_le_pow_right₀ hx1 (show 10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) * 1000 ≤ IsZmodLePred10 by omega)) h_step_hyp_5246)
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = 1 / 1000 by norm_num] at this
  have hw : x ^ (⌈A⌉₊ + ⌈a₄⌉₊ + 6) ≤ sc'.T ^ (1 / 243 : ℝ) := by
    have := core_arithmetic_le_lem_3420 hx1 val_fld_2864 _ 243 (by norm_num)
      (le_trans (pow_le_pow_right₀ hx1 (show (⌈A⌉₊ + ⌈a₄⌉₊ + 6) * 243 ≤ IsZmodLePred10 by omega)) h_step_hyp_5246)
    rwa [show ((243 : ℕ) : ℝ)⁻¹ = 1 / 243 by norm_num] at this
  have h_le_hyp_10774 : (1 : ℝ) ≤ x ^ ⌈a₄⌉₊ := one_le_pow₀ hx1
  have hua : x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ * x ^ 9 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    rw [← pow_add, ← pow_add]
    exact le_trans (pow_le_pow_right₀ hx1 (show ⌈a₄⌉₊ + ⌈a₄⌉₊ + 9 ≤ 10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) by omega)) hu
  have h_eq_hyp_7050 : 1 ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ := one_le_mul_of_one_le_of_one_le h_le_hyp_10774 h_le_hyp_10774
  have prop_fld_558 : x ^ 9 ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ * x ^ 9 := le_mul_of_one_le_left (by positivity) h_eq_hyp_7050
  have hu0 : 0 ≤ sc'.T ^ (1 / 1000 : ℝ) := by positivity
  have h_step_hyp_4510 : 3 * sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := core_arithmetic_le_lem_1460 val_fld_2864 (by
    linarith [core_arithmetic_exists_lem_630 1, core_arithmetic_exists_lem_630 2, pow_le_pow_right₀ hx1 (show 2 ≤ 9 by norm_num)])
  have h_le_hyp_1558 : (1 : ℝ) ≤ ((N * M' : ℕ) : ℝ) := by exact_mod_cast (by simpa using Nat.mul_le_mul hN hM' : 1 ≤ N * M')
  have h_step_hyp_5936 : x ^ a₄ ≤ x ^ ⌈a₄⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a₄)
  have hX1 : (1 : ℝ) ≤ x ^ a₄ := h_le_hyp_1558.trans hNM
  have h_le_hyp_1594 : (n : ℝ) ≤ x :=
    hnx.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)).trans (Real.rpow_one x).le)
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have h_le_hyp_11036 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have h_le_hyp_3954 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h_eq_hyp_352 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) = ((N * M' : ℕ) : ℝ) * ((r : ℝ) + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_card_eq_hyp_18 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * r := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_step_hyp_37940 : (Fintype.card (Fin N × Fin n × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * n := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hcF : (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) ≤ ((N * M' : ℕ) : ℝ) * n := by
    have h1 : ((n - r : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n r
    have h2 : (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h_step_hyp_59742 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ x ^ a₄ * (2 * x) := by
    rw [h_eq_hyp_352]
    exact mul_le_mul hNM (by linarith) (by positivity) (by positivity)
  have h_step_hyp_49362 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ x ^ ⌈a₄⌉₊ * (2 * x) :=
    h_step_hyp_59742.trans (mul_le_mul_of_nonneg_right h_step_hyp_5936 (by positivity))
  have h_step_hyp_63090 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := by
    rw [h_eq_hyp_352, h_card_eq_hyp_18]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_card_le_hyp_76 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) ≤ x ^ a₄ * x := by
    rw [h_card_eq_hyp_18]
    exact mul_le_mul hNM (hrn.trans h_le_hyp_1594) (by positivity) (by positivity)
  have h_le_hyp_6834 : (1 : ℝ) ≤ Fintype.card (Fin N × Fin r × Fin M') := by
    rw [h_card_eq_hyp_18]
    exact one_le_mul_of_one_le_of_one_le h_le_hyp_1558 h_le_hyp_11036
  have h_le_hyp_2018 : (1 : ℝ) ≤ Fintype.card (Fin N × Fin n × Fin M') := by
    rw [h_step_hyp_37940]
    exact one_le_mul_of_one_le_of_one_le h_le_hyp_1558 h_le_hyp_3954
  have h_mem_hyp_982 : (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ≤ x ^ ⌈a₄⌉₊ * x := by
    rw [h_step_hyp_37940]
    exact mul_le_mul (hNM.trans h_step_hyp_5936) h_le_hyp_1594 (by positivity) (by positivity)
  have hsq : ∀ y : ℝ, 1 ≤ y → Real.sqrt y ≤ y := fun y hy =>
    (Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y); linarith)).trans
      (Real.sqrt_sq (by linarith)).le
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_eq_hyp_10 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have h_mem_hyp_1610 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h_log_le_hyp_700 : Real.log 5 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h_le_hyp_650 : Real.log q + 10 * Real.log sc'.T ≤ (artinGaloisDef_162 : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity) h_step_hyp_13998
    rw [Real.log_mul polynomial_rings_eq_lem_1442.ne' (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have h_le_hyp_4128 : (artinGaloisDef_162 : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log q + 10 * Real.log sc'.T := by
    have := Real.log_le_log (by positivity) h_step_hyp_38894
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) polynomial_rings_eq_lem_1442.ne', Real.log_pow,
      Real.log_pow] at this
    push_cast at this
    linarith
  push_cast at diff_on_diff_exists_lem_8
  have h_le_hyp_14100 : 0 ≤ (cF : ℝ) * Real.log sc'.T := mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_196
  have h_le_hyp_13278 : (0 : ℝ) ≤ e₀ := Nat.cast_nonneg _
  have h_log_le_hyp_804 : (e₀ : ℝ) * Real.log 2 ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_log_eq_hyp_10.le h_le_hyp_13278
    linarith
  have h_log_le_hyp_1042 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ (e₀ : ℝ) * Real.log 2 := by linarith
  have h_log_le_hyp_152 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ x ^ 2 := h_log_le_hyp_1042.trans h_log_le_hyp_804
  have h_log_le_hyp_240 : (cS : ℝ) * Real.log sc'.T ≤ x ^ 2 := by
    have : 0 ≤ (r : ℝ) * Real.log 5 := mul_nonneg (Nat.cast_nonneg _) h_mem_hyp_1610
    linarith
  have hlm : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (convexMeasureDef_632 r (convexMeasureDef_286 e₀ artinGaloisDef_162) α) =
      ((convexMeasureDef_286 e₀ artinGaloisDef_162 α.2 : ℕ) : ℝ) * Real.log 2 := by
    intro α
    unfold convexMeasureDef_632
    push_cast
    exact Real.log_pow _ _
  have h_step_hyp_22430 := core_arithmetic_exists_lem_630 2
  have hx12 := core_arithmetic_exists_lem_630 1
  have h_le_hyp_9386 := core_arithmetic_exists_lem_630 3
  have h_step_hyp_56564 : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (convexMeasureDef_632 r (convexMeasureDef_286 e₀ artinGaloisDef_162) α) ≤ 2 * x ^ 3 := by
    intro α
    rw [hlm]
    unfold convexMeasureDef_286
    split_ifs
    · linarith [pow_nonneg hxpos.le 2]
    · linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have h_log_exp_le_hyp_4 : ∀ α : (Fin N × Fin M') × Fin (r + 1),
      (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ Real.log (convexMeasureDef_632 r (convexMeasureDef_286 e₀ artinGaloisDef_162) α) := by
    intro α
    rw [hlm]
    unfold convexMeasureDef_286
    split_ifs
    · exact h_log_le_hyp_1042
    · linarith
  have hqz : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (convexMeasureDef_632 r (convexMeasureDef_286 e₀ artinGaloisDef_162) α) ≤ x ^ 4 :=
    fun α => (h_step_hyp_56564 α).trans (by linarith [pow_nonneg hxpos.le 3])
  have matrix_linear_eq_lem_13028 : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx1
  have h_le_hyp_644 : max (Real.log sc'.Y) 0 ≤ |B| * x := max_le (h_step_hyp_22452.log_le_fld_68.trans h_ne_zero_hyp_872) (by positivity)
  have h_le_hyp_15048 : ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 ≤ x ^ 3 := by
    have h1 : ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 ≤ (3 * x) * (|B| * x) :=
      mul_le_mul (by linarith) h_le_hyp_644 (le_max_right _ _) (by positivity)
    have h2 : 3 * |B| * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlo : ((sc'.n : ℝ) + 2) * Real.log sc'.Y + cS * Real.log sc'.T ≤
      ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 + cS * Real.log sc'.T := by
    rw [hn']
    have h1 : ((n : ℝ) + 2) * Real.log sc'.Y ≤ ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h2 : 0 ≤ (r : ℝ) * Real.log 5 := mul_nonneg (Nat.cast_nonneg _) h_mem_hyp_1610
    linarith
  have h_le_hyp_5834 : 100 * x ^ 3 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    linarith [core_arithmetic_exists_lem_630 4, core_arithmetic_exists_lem_630 5, core_arithmetic_exists_lem_630 6, core_arithmetic_exists_lem_630 7, core_arithmetic_exists_lem_630 8, pow_nonneg hxpos.le 3, pow_nonneg hxpos.le 4, pow_nonneg hxpos.le 5, pow_nonneg hxpos.le 6,
      pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
  have h_le_hyp_8622 : x ^ 2 ≤ sc'.T := by linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hUT : sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T ≤ sc'.T / 4 := by
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hsupp := hsup r (by omega) (((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 +
    cS * Real.log sc'.T) (sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T) hlo hUT
  have h_step_hyp_45116 : ∀ c : ℕ, c ≤ ce → sc'.e ≤ (sc'.T ^ c)⁻¹ := fun c hc => by
    rw [matrix_linear_eq_zero_lem_1192, ← hT']
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hc)
  have hed : sc'.e ≤ (sc'.T ^ cd)⁻¹ := h_step_hyp_45116 cd (by omega)
  have matrix_linear_eq_lem_4016 : sc'.e ≤ (sc'.T ^ cr)⁻¹ := h_step_hyp_45116 cr (by omega)
  have h_step_hyp_7150 : ∀ α : (Fin N × Fin M') × Fin (r + 1), (convexMeasureDef_310 r (fun α : Fin N × Fin M' => g α.1) α).ConvexMeasureSitesNs2 r 0 (logDef_38 η) :=
    convex_measure_prop_lem_1620 h_lt_hyp_1032 (fun ℓ k hk => h_step_hyp_43736 ℓ.1 k hk) (fun ℓ k => hg ℓ.1 k)
  have h_step_hyp_52930 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ 2 * x ^ ⌈a₄⌉₊ * x ^ 5 := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_49362 (by positivity : (0 : ℝ) ≤ x ^ 4)
    linarith
  have h_le_hyp_4018 : 2 * x ^ 5 ≤ x ^ 9 := by
    linarith [core_arithmetic_exists_lem_630 5, core_arithmetic_exists_lem_630 6, core_arithmetic_exists_lem_630 7, core_arithmetic_exists_lem_630 8, pow_nonneg hxpos.le 5, pow_nonneg hxpos.le 6, pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
  have h_le_hyp_11696 : x ^ ⌈a₄⌉₊ * x ^ 9 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hua
    have := mul_le_mul_of_nonneg_right h_le_hyp_10774 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊ * x ^ 9)
    linarith
  have hcz : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    refine h_step_hyp_52930.trans (le_trans ?_ h_le_hyp_11696)
    have := mul_le_mul_of_nonneg_left h_le_hyp_4018 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊)
    linarith
  have h_step_hyp_38124 : sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := by linarith
  have h_card_le_hyp_238 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ sc'.T := hcz.trans h_step_hyp_38124
  have h_step_hyp_31008 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) * x ^ 4 ≤ sc'.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right h_step_hyp_63090 (by positivity)) hcz
  have h_card_le_hyp_376 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) * x ^ 4 ≤ sc'.T := h_step_hyp_31008.trans h_step_hyp_38124
  have h_card_lt_hyp : ConvexMeasureStruct30 ((H * sc'.T) ^ 2) sc'.T (1 / sc'.T) :=
    core_arithmetic_prop_lem_2804 h_step_hyp_14216 (le_trans (pow_le_pow_right₀ val_fld_5822 (show 3 ≤ c₄ by omega)) hHT)
      (le_trans (pow_le_pow_right₀ h_le_hyp_9742 (show 280 ≤ c₄ by omega)) h_step_hyp_22452.prop_fld_1558)
  have h_step_hyp_21528 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    have hs1 : (1 : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := h_le_hyp_6834.trans h_step_hyp_63090
    have h1 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤
        x ^ ⌈a₄⌉₊ * (x ^ ⌈a₄⌉₊ * (2 * x)) :=
      mul_le_mul (h_le_hyp_10326.trans h_step_hyp_5936) ((hsq _ hs1).trans h_step_hyp_49362) (Real.sqrt_nonneg _) (by positivity)
    refine h1.trans (le_trans ?_ hua)
    have h2 : 2 * x ≤ x ^ 9 := by
      have := pow_le_pow_right₀ hx1 (by norm_num : 2 ≤ 9)
      linarith [core_arithmetic_exists_lem_630 1]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊)
    linarith
  have h_step_hyp_33862 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤ sc'.T / 2 := by linarith
  have h_step_hyp_38272 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) + 1 / sc'.T ≤ sc'.T / 2 := by
    have : 1 / sc'.T ≤ 1 := (div_le_one val_fld_2864).mpr val_fld_5822
    linarith
  have h_ne_zero_hyp_280 : (0 : ℝ) ≤ H := by linarith
  have h_le_hyp_1048 : ∀ s : ℕ, ((convexMeasureDef_286 e₀ artinGaloisDef_162 s : ℕ) : ℝ) * Real.log 2 ≤ 2 * x ^ 3 := by
    intro s
    unfold convexMeasureDef_286
    split_ifs
    · linarith [pow_nonneg hxpos.le 2]
    · linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have h_step_hyp_35682 : logCardSumDef_2 H η r (fun α : Fin N × Fin M' => g α.1) (convexMeasureDef_286 e₀ artinGaloisDef_162) E ≤ H * sc'.T := by
    refine (card_le_of_log_lem (Λ := Fin N × Fin M') h_ne_zero_hyp_280 h_lt_hyp_1032 h_le_hyp_6070 (fun α : Fin N × Fin M' => g α.1) (fun ℓ k => hg ℓ.1 k) (convexMeasureDef_286 e₀ artinGaloisDef_162) E (2 * x ^ 3) h_le_hyp_1048).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ h_ne_zero_hyp_280
    have h_eq_hyp_3566 := mul_le_mul_of_nonneg_right (hrn.trans h_le_hyp_1594) (pow_nonneg hxpos.le 3)
    have core_arithmetic_eq_lem_23628 : 3 * (r : ℝ) * (2 * x ^ 3) + E ≤ 7 * x ^ 6 := by
      linarith [core_arithmetic_exists_lem_630 4, core_arithmetic_exists_lem_630 5, pow_nonneg hxpos.le 4, pow_nonneg hxpos.le 5]
    have hc1 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * (3 * (r : ℝ) * (2 * x ^ 3) + E) ≤
        (x ^ ⌈a₄⌉₊ * (2 * x)) * (7 * x ^ 6) :=
      mul_le_mul h_step_hyp_49362 core_arithmetic_eq_lem_23628 (by positivity) (by positivity)
    have h7 : 14 * x ^ 7 ≤ x ^ 9 := by
      linarith [core_arithmetic_exists_lem_630 7, core_arithmetic_exists_lem_630 8, pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
    have norm_le_lem_26 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊)
    linarith
  have h_le_hyp_11290 : 2 * 10 ^ 10 ≤ H * sc'.T := le_trans (by norm_num) (h_step_hyp_14216.trans h_le_hyp_2872)
  have h_step_hyp_7020 : 2 * (H * sc'.T) ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left h_le_hyp_11290 (by linarith : (0 : ℝ) ≤ H * sc'.T)
    linarith
  have h_le_hyp_4568 : logCardSumDef_2 H η r (fun α : Fin N × Fin M' => g α.1) (convexMeasureDef_286 e₀ artinGaloisDef_162) E ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    linarith
  have h_log_hyp_260 : Real.log ((H * sc'.T) ^ 2) ≤ x ^ 2 := by
    rw [Real.log_pow]
    push_cast
    linarith
  have h_le_hyp_12140 : sc'.T ^ 7 ≤ H := le_trans (pow_le_pow_right₀ val_fld_5822 (show 7 ≤ 14 by norm_num)) h_le_hyp_11770
  have h_log_hyp_188 : sc'.T ^ 6 * Real.log ((H * sc'.T) ^ 2) ≤ sc'.T ^ 7 := by
    have := mul_le_mul_of_nonneg_left (h_log_hyp_260.trans h_le_hyp_8622) (by positivity : (0 : ℝ) ≤ sc'.T ^ 6)
    linarith
  have h_le_hyp_12084 : sc'.T ^ 7 ≤ H * sc'.T := h_le_hyp_12140.trans (le_mul_of_one_le_right h_ne_zero_hyp_280 val_fld_5822)
  have h_le_hyp_5952 : logCardSumDef_2 H η r (fun α : Fin N × Fin M' => g α.1) (convexMeasureDef_286 e₀ artinGaloisDef_162) E +
      sc'.T ^ 6 * Real.log ((H * sc'.T) ^ 2) ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    linarith
  have h_mem_hyp_3974 : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (convexMeasureDef_632 r (convexMeasureDef_286 e₀ artinGaloisDef_162) α) + 30 * Real.log sc'.T ≤
      sc'.T ^ (1 / 1000 : ℝ) / 2 := fun α => by
    have := h_step_hyp_56564 α
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hloc : ∀ c : ℕ, (c : ℝ) ≤ cd + cr → ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 +
      cS * Real.log sc'.T + (c + 30) * Real.log sc'.T ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun c hc => by
    have h1 : ((c : ℝ) + 30) * Real.log sc'.T ≤ x * (|B| * x) :=
      mul_le_mul (by linarith) h_log_le_hyp_298 h_log_le_hyp_196 (by linarith)
    have h2 : |B| * x * x ≤ x * x * x := by
      have := mul_le_mul_of_nonneg_right (by linarith : |B| ≤ x) (by positivity : (0 : ℝ) ≤ x * x)
      linarith
    have h3 : (r : ℝ) * Real.log 5 ≤ x * 4 := mul_le_mul (hrn.trans h_le_hyp_1594) h_log_le_hyp_700 h_mem_hyp_1610 (by linarith)
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have h_eq_hyp_3456 := hloc cd (by linarith)
  have h_eq_hyp_5228 := hloc cr (by linarith)
  have h_log_le_hyp_308 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤
      ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 + cS * Real.log sc'.T := by
    have : 0 ≤ ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 := mul_nonneg (by positivity) (le_max_right _ _)
    linarith
  have h_eq_hyp_734 : sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hpos : 0 < Fintype.card (Fin N × Fin r × Fin M') := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hN (Nat.mul_pos hr1 hM')
  obtain ⟨s1, -, -⟩ := h_step_hyp_35236 (w := w) (sc := sc') (h := H) (η := η) (m := r) (k₀ := 0) (k₁ := logDef_38 η)
    (z := x ^ 4) (S := (H * sc'.T) ^ 2) (S₁ := sc'.T) (h_step_hyp_30626 := 1 / sc'.T) (convexMeasureDef_414 N r M') h_step_hyp_17974 hed hsupp h_step_hyp_7150
    h_log_exp_le_hyp_4 hqz matrix_linear_eq_lem_13028 hcz h_card_lt_hyp h_step_hyp_33862 h_card_le_hyp_238 h_le_hyp_4568 h_mem_hyp_3974 h_eq_hyp_3456 h_log_le_hyp_308 h_eq_hyp_734 hpos st
  have h_log_le_hyp_834 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ Real.log q := h_log_le_hyp_152.trans norm_le_lem_540
  have h_step_hyp_38902 : ∀ a : Fin N × Fin r × Fin M', (q : ℝ) * sc'.T ^ 4 ≤
      (convexMeasureDef_632 r (convexMeasureDef_286 e₀ artinGaloisDef_162) (convexMeasureDef_414 N r M' (Sum.inl a)) : ℝ) := by
    intro a
    rw [convex_measure_eq_lem_4478]
    push_cast
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (Nat.cast_nonneg _)) h_step_hyp_13998
  have h_lt_hyp_1972 : 1 ≤ Fintype.card (Fin N × Fin r × Fin M') := hpos
  obtain ⟨s2, -, -⟩ := hres (w := w) (sc := sc') (h := H) (η := η) (m := r) (k₀ := 0) (k₁ := logDef_38 η)
    (z := x ^ 4) (S := (H * sc'.T) ^ 2) (S₁ := sc'.T) (h_step_hyp_30626 := 1 / sc'.T) (fun _ => q) h_step_hyp_17974 matrix_linear_eq_lem_4016 hsupp
    (fun a => h_step_hyp_7150 _) (fun a => h_log_exp_le_hyp_4 _) (fun a => hqz _) matrix_linear_eq_lem_13028 h_step_hyp_31008 h_card_lt_hyp h_step_hyp_38272 h_card_le_hyp_376 h_le_hyp_5952 (fun a => h_mem_hyp_3974 _) h_eq_hyp_5228 h_log_le_hyp_308
    h_eq_hyp_734 h_step_hyp_38902 (fun _ => h_log_le_hyp_834) h_lt_hyp_1972 s1
  have h_eq_hyp_7744 : (fun a : Fin N × Fin r × Fin M' =>
      convexMeasureDef_310 r (fun α : Fin N × Fin M' => g α.1) (convexMeasureDef_414 N r M' (Sum.inl a))) =
      fun β : Fin N × Fin r × Fin M' => AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g β.1 k - β.2.1 :=
    funext fun a => convex_measure_eq_lem_1298 g a
  rw [h_eq_hyp_7744] at s2
  have h_le_hyp_12368 : 0 ≤ o₁ sc' := by unfold o₁ ConvexMeasureNs1482.tendstoDef; positivity
  refine ⟨_, _, _, _, ?_, ?_, add_nonneg (add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _)) h_le_hyp_12368) h_le_hyp_12368, ?_, ⟨s2⟩⟩
  ·
    have h3 : 3 * sc'.T ^ 7 ≤ sc'.T ^ 14 := by
      have := pow_le_pow_right₀ val_fld_5822 (by norm_num : 8 ≤ 14)
      have h_dvd_hyp_30 := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ sc'.T by linarith) (pow_nonneg val_fld_2864.le 7)
      linarith
    linarith
  ·
    exact sqrt_le_of_abs_lem (by linarith) h_step_hyp_48770 val_fld_5822 hX1 h_le_hyp_10326 (h_le_hyp_6834.trans h_step_hyp_63090) h_step_hyp_59742 h_le_hyp_6834 h_card_le_hyp_76 h_log_le_hyp_196 h_log_le_hyp_298 hR
  ·
    have hcc : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ 4 * Fintype.card (Fin N × Fin r × Fin M') := by
      rw [h_eq_hyp_352, h_card_eq_hyp_18]
      have := mul_le_mul_of_nonneg_left (show (r : ℝ) + 1 ≤ 4 * r by linarith)
        (by positivity : (0 : ℝ) ≤ ((N * M' : ℕ) : ℝ))
      linarith
    exact sqrt_prop_lem_8 ⌈A⌉₊ ⌈a₄⌉₊ (by linarith) val_fld_5822 hw hε0 prop_fld_734 (Nat.le_ceil A) h_le_hyp_1830 (by unfold o₁ ConvexMeasureNs1482.tendstoDef; rfl) h_le_hyp_2018 h_mem_hyp_982
      (hcF.trans h_step_hyp_37940.symm.le) (by linarith) hcc

end ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs2028
