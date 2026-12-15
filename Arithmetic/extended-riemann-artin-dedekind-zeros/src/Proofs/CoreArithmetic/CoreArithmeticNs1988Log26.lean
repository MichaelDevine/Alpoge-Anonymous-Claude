module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogExpIff

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs1988

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem log_prop_lem_26 {σ₀ : Type} {η : ℝ} {m r : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hr : 1 ≤ r)
    (h_step_hyp_33998 : IsExpNeZeroPred η m g) (a : σ₀) (l : ℕ) :
    (IsCoreArithmeticLtPred40 r (g a) l).ConvexMeasureSitesNs2 m 0 ⌈Real.log 1.47 / η⌉ := by
  have hr' : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [IsCoreArithmeticLtPred40]
    split_ifs with h1 h2 h2
    · apply div_le_div_of_nonneg_right _ hr'.le
      exact_mod_cast (by omega)
    all_goals first | positivity | exact le_rfl | (exfalso; omega)
  · intro j k
    simp only [IsCoreArithmeticLtPred40]
    split_ifs with h1
    · rw [div_le_one hr']
      have : (5 * r + (r - (l + j)) - (l + j + 1 - g a k) : ℕ) ≤ 10 * r := by omega
      exact_mod_cast this
    · positivity
  · intro j k hj
    have : ¬ j < g a k := by have := h_step_hyp_33998.1 a k; omega
    simp [IsCoreArithmeticLtPred40, this]
  · intro j k coeff_ne_zero_of_val_lem
    have hj : j < g a k := by
      by_contra hj
      exact coeff_ne_zero_of_val_lem (by simp [IsCoreArithmeticLtPred40, hj])
    obtain ⟨h1, h2⟩ := h_step_hyp_33998.2 a k (by omega)
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      linarith
    · have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      have h4 : (k : ℝ) + 1 ≤ Real.log 1.47 / η := by rw [le_div_iff₀ hη]; exact h3
      have h5 : ((k + 1 : ℤ) : ℝ) ≤ ⌈Real.log 1.47 / η⌉ := by
        push_cast
        exact le_trans h4 (Int.le_ceil _)
      have core_arithmetic_eq_lem_23628 : k + 1 ≤ ⌈Real.log 1.47 / η⌉ := by exact_mod_cast h5
      omega

theorem log_card_le_lem_124 (hH : IsExpGaloisExistsPred) : ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → 0 < η → η ≤ 1 / 10000 → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ (Q₀ : ℕ) [NeZero Q₀], sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ → Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (∀ α : σ₀ × Fin (r + 1), w.ConvexMeasureNs1206 sc Q₀ ((IsCoreArithmeticLtPred40 r (g α.1) α.2).convex_measure_eq_lem_2594 h η)) := by
  intro ce
  obtain ⟨cF, hF⟩ := CoreArithmeticNs2200.ConvexMeasureNs1724.log_le_lem_414 hH ce
  refine ⟨max cF 1, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g h_step_hyp_62178 h_step_hyp_55878 h1r hrm hmn h_step_hyp_33998 h_lt_hyp_1032 h_le_hyp_6070 _ Q₀ _ h_step_hyp_43780 h_log_le_hyp_1158
  have hcF : cF ≤ c := le_trans (le_max_left _ _) hc
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_62178.prop_fld_1688
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have h_le_hyp_4734 : 1 ≤ h * sc.T := by nlinarith
  have h_le_hyp_1548 : η ≤ 1 / 50 := by linarith
  have prop_fld_1586 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith [h_step_hyp_55878.ge]) (by omega)) h_step_hyp_55878.pow_le
  have h_le_hyp_10706 : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_le_hyp_4734 hcF
  have h_le_hyp_11368 : 1 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
    have h1 := (sc.computable_exists_lem_38 P hP)
    have h2 : 1 ≤ sc.lo := le_trans (one_le_pow₀ h_le_hyp_4734) h_step_hyp_62178.convex_measure_le_lem_1784
    linarith [h1.1, h1.2]
  set k₁ : ℤ := ⌈Real.log 1.47 / η⌉ with hk₁
  set matrixLinearDef_1292 := CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred infPlaceFinPlaceDiscrDef h_lt_hyp_1032 h_le_hyp_1548 0 k₁ with hgr
  have hβ : matrixLinearDef_1292.β = h := by simp [matrixLinearDef_1292, CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred]
  have diff_on_diff_exists_lem_8 : Real.log 1.47 ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.47)
    linarith
  have hx0 : 0 ≤ Real.log 1.47 / η := div_nonneg (Real.log_nonneg (by norm_num)) h_lt_hyp_1032.le
  have h_le_hyp_906 : 0 ≤ k₁ := Int.ceil_nonneg hx0
  have hK : (matrixLinearDef_1292.K : ℝ) = k₁ := by
    simp only [matrixLinearDef_1292, CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred, sub_zero]
    exact_mod_cast Int.toNat_of_nonneg h_le_hyp_906
  have h_log_lt_hyp_60 : (k₁ : ℝ) < Real.log 1.47 / η + 1 := Int.ceil_lt_add_one _
  have h_mem_hyp_2110 : matrixLinearDef_1292.η = η := by simp [matrixLinearDef_1292, CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred]
  have h_eq_hyp_6304 : ArtinGaloisNs1314 cF sc matrixLinearDef_1292 sc.T := by
    refine ⟨?_, ?_, ?_, ?_, ?_, h_step_hyp_62178.prop_fld_1294, ?_, h_step_hyp_62178.artin_galois_le_lem_1012⟩
    · rw [hK]
      have h1 : Real.log 1.47 / η ≤ 1 / 2 * η⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right diff_on_diff_exists_lem_8 (inv_nonneg.2 h_lt_hyp_1032.le)
      have h2 := h_step_hyp_55878.eta
      have h3 := h_step_hyp_55878.ge
      nlinarith
    · rw [hK, h_mem_hyp_2110]
      have h1 : (k₁ : ℝ) * η ≤ 1 := by
        have : (k₁ : ℝ) * η < (Real.log 1.47 / η + 1) * η := mul_lt_mul_of_pos_right h_log_lt_hyp_60 h_lt_hyp_1032
        rw [add_mul, div_mul_cancel₀ _ h_lt_hyp_1032.ne'] at this
        linarith
      have h2 : Real.exp ((k₁ : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.2 h1
      have h3 := Real.exp_one_lt_d9
      linarith
    · rw [hβ]; exact le_trans (pow_le_pow_right₀ val_fld_5822 hcF) h_step_hyp_62178.prop_fld_1688
    · rw [hβ]; exact le_trans h_le_hyp_10706 h_step_hyp_62178.convex_measure_le_lem_1784
    · rw [hβ]; exact le_trans h_le_hyp_10706 h_step_hyp_62178.prop_fld_1558
    · intro P hP
      obtain ⟨h1, h2⟩ := h_step_hyp_62178.thin P hP
      refine ⟨h1, le_trans h2 ?_⟩
      have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ :=
        inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ val_fld_5822 hcF)
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hG : (matrixLinearDef_1292.β * sc.T) ^ cF ≤ sc.G := by rw [hβ]; exact le_trans h_le_hyp_10706 h_step_hyp_62178.prop_fld_2206
  have hτ : matrixLinearDef_1292.β⁻¹ ≤ sc.τ := by rw [hβ]; exact h_step_hyp_62178.prop_fld_1580
  have hmn' : m ≤ sc.n := by exact_mod_cast hmn
  have h_step_hyp_34450 : sc.Y ^ sc.n * (matrixLinearDef_1292.β * sc.T) ^ cF ≤ Q₀ := by
    rw [hβ]
    refine le_trans (mul_le_mul (pow_le_pow_right₀ h_le_hyp_11368 (by omega)) h_le_hyp_10706 (by positivity)
      (by positivity)) h_step_hyp_43780
  have h_log_height_hyp_12 : Real.log Q₀ ≤ sc.T := by
    refine le_trans h_log_le_hyp_1158 ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  refine ⟨fun α => Classical.choice ?_⟩
  obtain ⟨hIs, hle, h_mem_hyp_1824, -⟩ := CoreArithmeticNs2200.ConvexMeasureNs1724.convex_measure_ne_zero_of_cont_mono_lem (IsCoreArithmeticLtPred40 r (g α.1) α.2)
    (log_prop_lem_26 h_lt_hyp_1032 h1r h_step_hyp_33998 α.1 α.2) infPlaceFinPlaceDiscrDef h_lt_hyp_1032 h_le_hyp_1548
  have h_step_hyp_34870 : ConvexMeasureNs1910 sc.n ((IsCoreArithmeticLtPred40 r (g α.1) α.2).convex_measure_eq_lem_2594 h η) :=
    ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun j hj => hIs.2.2.2 j (le_trans hmn' hj)⟩
  exact hF w sc matrixLinearDef_1292 h_eq_hyp_6304 hG h_step_hyp_62178.polynomial_rings_iff_lem_178 hτ _ Q₀ h_step_hyp_34870 h_mem_hyp_1824 hle h_step_hyp_34450 h_log_height_hyp_12

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs1988
