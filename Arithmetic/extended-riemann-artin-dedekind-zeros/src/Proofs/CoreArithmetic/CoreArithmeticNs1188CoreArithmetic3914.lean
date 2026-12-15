module
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs318LogExists62

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs1188

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.Filter

open Classical

private theorem core_arithmetic_prop_lem_3914 {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hg : IsExpNeZeroPred η m g) (a : σ₀) :
    (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g a)).ConvexMeasureSitesNs2 m 0 (logDef_38 η) := by
  refine ⟨fun k i j hij => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs <;> simp
  · have h1 : ¬ j < g a k := not_lt.2 (le_trans (hg.1 a k) hj)
    simp [AbelianHeightsNs136.IsCoreArithmeticLtPred22, h1]
  · have hj : j < g a k := by
      by_contra h1
      exact coeff_ne_zero_of_val_lem (by simp [AbelianHeightsNs136.IsCoreArithmeticLtPred22, h1])
    obtain ⟨h_eq_hyp_6380, h_eq_hyp_6864⟩ := hg.2 a k (by omega)
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have hneg : (k : ℝ) * η < 0 := by nlinarith
      have := Real.exp_lt_exp.2 hneg
      rw [Real.exp_zero] at this
      linarith
    · have hle : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact h_eq_hyp_6864
      have hlt : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      have hk : (k : ℝ) < Real.log 1.8 / η := by
        rw [lt_div_iff₀ hη]
        nlinarith
      exact Int.lt_ceil.2 hk

theorem log_card_le_lem_276 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) (U : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → Real.log q ≤ Θ → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ Q₀ : ℕ, (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ →
      Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T →
    ∃ (Q₁ : ℕ) (_ : NeZero Q₁), (q : ℝ) * sc.T ^ 10 ≤ Q₁ ∧ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ ∧
      3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ ∧ Real.log Q₁ ≤ U ∧
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (∀ a : σ₀, w.ConvexMeasureNs1206 sc Q₁ ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g a)).convex_measure_eq_lem_2594 h η)) := by
  obtain ⟨h_step_hyp_17068, hce⟩ := CombinatoricsGraphNs678.CoreArithmeticNs318.log_exists_lem_62 hH
  refine ⟨h_step_hyp_17068, fun ce h_le_hyp_2610 => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hce ce h_le_hyp_2610
  refine ⟨4, fun C hC => ⟨max c₁ 2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' U h_step_hyp_62178 h_step_hyp_55878 hr1 hrm hmn h_step_hyp_33998 hq hq' val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_56632 Q₀ h_step_hyp_43780 h_step_hyp_41862 h_log_hyp_568
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have norm_le_lem_26 : 2000 ≤ c := le_trans (le_max_right _ _) hc
  have h_le_hyp_3842 : (2000 : ℝ) ≤ c := by exact_mod_cast norm_le_lem_26
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have val_fld_5668 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le h_lt_hyp_1728]
    have := Real.exp_one_lt_d9
    linarith [sc.artin_galois_le_lem_1846]
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_62178.prop_fld_1688
  have h_le_hyp_4734 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_le_hyp_11368 : 1 ≤ sc.Y := by
    have coeff_ne_zero_of_val_lem : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
      rw [hS, Finset.sum_empty] at h1
      norm_num at h1
    obtain ⟨P, hP⟩ := coeff_ne_zero_of_val_lem
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
    have h_step_hyp_49020 := (sc.computable_exists_lem_38 P hP).2
    have : ((P : ℕ) : ℝ) ≤ sc.Y := h_step_hyp_49020
    linarith
  have h_le_hyp_10924 : (1 : ℝ) ≤ q' :=
    le_trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_hyp_11368) (one_le_pow₀ h_le_hyp_4734)) hq'
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have h_le_hyp_9954 : (1 : ℝ) ≤ Q₀ := le_trans (one_le_mul_of_one_le_of_one_le h_le_hyp_10924 h_ne_zero_hyp_2010) h_step_hyp_43780
  have h_lt_hyp_814 : (0 : ℝ) < Q₀ := by linarith
  have h_log_le_hyp_1158 : 10 * Real.log sc.T ≤ Real.log Q₀ := by
    have h1 := Real.log_le_log (by positivity) h_step_hyp_43780
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have h2 := Real.log_nonneg h_le_hyp_10924
    push_cast at h1
    linarith
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast h_step_hyp_55878.prop_fld_2204
  have h_le_hyp_2696 : 4 * (sc.n : ℝ) ≤ C * sc.n := mul_le_mul_of_nonneg_right hC core_arithmetic_le_lem_1142
  have prop_fld_2202 : 2000 * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right h_le_hyp_3842 (by linarith)
  have h_step_hyp_53834 : 2005 * Real.log sc.T ≤ U := by linarith
  have hΘ : Θ ≤ U / 10 := by
    have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [h_step_hyp_55878.ge]
    have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    have htT : (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]
      norm_num
    have deriv_coeff_nat_deg_le_lem_6 : (Θ ^ 2) ^ (1000 : ℕ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) := by
      rw [htT, ← pow_mul]
      exact le_trans (pow_le_pow_right₀ h_le_hyp_10286 norm_le_lem_26) h_step_hyp_55878.pow_le
    have hsq : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := le_of_pow_le_pow_left₀ (by norm_num) matrix_linear_exists_lem_1318 deriv_coeff_nat_deg_le_lem_6
    have h_le_hyp_11280 : 100 * Θ ≤ Θ ^ 2 := by nlinarith [h_step_hyp_55878.ge]
    linarith
  have val_fld_1424 : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])) h_ne_zero_hyp_2010
  have h_eq_hyp_9456 : (Q₀ : ℝ) ≤ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by
    have e : (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = (Q₀ : ℝ) * (3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10) := by ring
    rw [e]
    exact le_mul_of_one_le_right h_lt_hyp_814.le val_fld_1424
  have hb1 : (1 : ℝ) ≤ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := le_trans h_le_hyp_9954 h_eq_hyp_9456
  have hM1 : (1 : ℝ) ≤ max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := le_trans hb1 (le_max_right _ _)
  have h_ne_zero_hyp_806 : max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := Nat.le_ceil _
  have hcM : (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ 2 * max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10))
    linarith
  have hcpos : (0 : ℝ) < (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := by linarith
  have h_log_hyp_354 : Real.log ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) + Real.log 2 ≤ U := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have hr1 : Real.log ((r : ℝ) + 1) ≤ r := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 1)
      linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h_step_hyp_28382 : (r : ℝ) * Real.log 3 ≤ r * 2 := mul_le_mul_of_nonneg_left h3 hr0
    push_cast
    linarith
  have h_log_lt_hyp_6 : 0 < q → Real.log ((q : ℝ) * sc.T ^ 10) + Real.log 2 ≤ U := by
    intro polynomial_rings_eq_lem_1442
    have h_step_hyp_23164 : (0 : ℝ) < q := by exact_mod_cast polynomial_rings_eq_lem_1442
    rw [Real.log_mul h_step_hyp_23164.ne' (by positivity), Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    push_cast
    linarith
  have h_le_hyp_3986 : Real.log (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ U := by
    have h1 : Real.log (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ Real.log 2 + Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log hcpos hcM
    rcases le_total ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) with hab | hab
    · have hm : Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) = Real.log ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by rw [max_eq_right hab]
      linarith
    · have hm : Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) = Real.log ((q : ℝ) * sc.T ^ 10) := by rw [max_eq_left hab]
      have polynomial_rings_eq_lem_1442 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · rw [h0] at hab
          simp at hab
          linarith
        · exact h0
      linarith [h_log_lt_hyp_6 polynomial_rings_eq_lem_1442]
  have h_le_hyp_1214 : (Q₀ : ℝ) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := le_trans h_eq_hyp_9456 (le_trans (le_max_right _ _) h_ne_zero_hyp_806)
  have h_log_le_hyp_380 : Real.log Q₀ ≤ U := by linarith
  have htT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  haveI coeff_ne_zero_of_val_lem : NeZero ⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ := ⟨by
    intro h0
    rw [h0] at hcpos
    simp at hcpos⟩
  have h_step_hyp_39882 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ (q' : ℝ) := by
    refine le_trans ?_ hq'
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_hyp_11368 (by omega)) (by positivity)
  have h_le_hyp_2012 : (q' : ℝ) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := by
    have : (q' : ℝ) ≤ (q' : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) h_ne_zero_hyp_2010
    linarith
  have h_step_hyp_23306 := hc₁ c hc1 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q' h_step_hyp_62178 h_step_hyp_55878 hmn h_step_hyp_39882
  refine ⟨⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊, coeff_ne_zero_of_val_lem, le_trans (le_max_left _ _) h_ne_zero_hyp_806, le_trans (le_max_right _ _) h_ne_zero_hyp_806,
    le_trans h_step_hyp_41862 (Real.log_le_log h_lt_hyp_814 h_le_hyp_1214), h_le_hyp_3986, by linarith,
    ⟨fun a => Classical.choice ((h_step_hyp_23306 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g a)) (core_arithmetic_prop_lem_3914 h_step_hyp_55878.coeff_eq_lem_930 h_step_hyp_33998 a)).2
      ⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ h_le_hyp_2012 (by linarith))⟩⟩

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs1188
