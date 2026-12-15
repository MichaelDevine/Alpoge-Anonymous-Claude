module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CombinatoricsGraphNs678MatrixLinearNs104
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.CoreArithmetic.CoreArithmeticNs1202CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs318LogExists62

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem combinatorics_graph_eq_lem_778 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → AbelianHeightsNs136)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    MatrixLinearNs104 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    ∀ Y : CoreArithmeticStruct356 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em,
    ∃ (h_step_hyp_55514 : ∀ α, ZmodLogZmodStruct w sc q ((coreArithmeticDef_464 (a α) (1 / 2)).convex_measure_eq_lem_2594 h η))
      (h_step_hyp_50368 : ∀ α, ZmodLogZmodStruct w sc q₂ ((coreArithmeticDef_1882 (a α) (1 / 2)).convex_measure_eq_lem_2594 h η)),
    (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (h_step_hyp_55514 α)) ∧ (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (h_step_hyp_50368 α)) ∧
    MatrixLinearExpansionNs (ConvexMeasureNs1482.IsZmodZmodPropPred24 (1 / 2) (fun _ : σ => q₂) Y.y) (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50368 α).toConvexMeasureNs1988))
      ((e + ConvexMeasureNs1482.tendstoDef sc 9) * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_step_hyp_17880, hG⟩ := CoreArithmeticNs318.log_exists_lem_62 hH
  refine ⟨max h_step_hyp_17880 20, fun ce hce => ?_⟩
  obtain ⟨cG, polyCoeffSumDef_2⟩ := hG ce (le_trans (le_max_left _ _) hce)
  refine ⟨max cG 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y
  have h_le_hyp_3372 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have h_le_hyp_10694 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have h_cont_hyp_150 := polyCoeffSumDef_2 c (le_trans (le_max_left _ _) hc)
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := H.step.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_le_hyp_4388
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 h_le_hyp_10694) H.step.pow_le
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have core_arithmetic_eq_of_matrix_lem_356 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 val_fld_2864.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)) deriv_coeff_nat_deg_le_lem_6
  have h_le_hyp_5096 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have key : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have h_step_hyp_56632 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := by
    unfold ConvexMeasureNs1482.IsTendstoEqPred20
    refine ⟨?_, le_trans H.step.coreArithmeticDef_1150 key, ?_⟩
    · calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
        _ ≤ Θ ^ 3000 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
        _ ≤ sc.T := deriv_coeff_nat_deg_le_lem_6
    · rw [H.prime_val_lt_lem_2.polynomial_rings_iff_lem_178, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg val_fld_2864.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 h_le_hyp_3372)
  have h_step_hyp_59844 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := H.step.names.trans key
  have h_step_hyp_58010 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have h_step_hyp_35324 : (q₃ : ℝ) ≤ q₁' := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010) H.val_fld_96
  have h_le_hyp_7186 : (q₁' : ℝ) ≤ q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010) H.val_fld_706
  have h_step_hyp_49656 : (q₂ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010) H.val_fld_118
  have h_le_hyp_13160 : (q₃ : ℝ) ≤ q₂ := h_step_hyp_35324.trans h_le_hyp_7186
  have h_le_hyp_13764 : (q₃ : ℝ) ≤ q := h_le_hyp_13160.trans h_step_hyp_49656
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_ne_zero_hyp_730 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have h_le_hyp_3928 : (q₂ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) h_ne_zero_hyp_730.le) H.val_fld_118
  have hlq : Real.log q ≤ Θ := H.log_le_fld_12
  have h_step_hyp_17102 : Real.log q₂ ≤ Θ := (Real.log_le_log h_ne_zero_hyp_730 h_step_hyp_49656).trans H.log_le_fld_12
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := by
    have h1 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) H.prime_val_lt_lem_2.prop_fld_1688
    calc Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log val_fld_2864 (le_mul_of_one_le_left val_fld_2864.le h1)
      _ ≤ Θ := H.step.hT
  have h_log_eq_hyp_6 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨N, hN1, h_le_hyp_1950, h_log_le_hyp_632⟩ : ∃ N : ℕ, sc.T ≤ N ∧ (0 : ℝ) < N ∧ Real.log N ≤ 1 + Θ := by
    refine ⟨⌈sc.T⌉₊, Nat.le_ceil _, lt_of_lt_of_le val_fld_2864 (Nat.le_ceil _), ?_⟩
    have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by have := Nat.ceil_lt_add_one val_fld_2864.le; linarith
    calc Real.log ⌈sc.T⌉₊ ≤ Real.log (2 * sc.T) := Real.log_le_log (lt_of_lt_of_le val_fld_2864 (Nat.le_ceil _)) hN2
      _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) val_fld_2864.ne'
      _ ≤ 1 + Θ := by linarith
  have h_le_hyp_12796 : 0 < N := Nat.cast_pos.mp h_le_hyp_1950
  obtain ⟨Q, h_ne_zero_hyp_604, hQ, h_step_hyp_58704⟩ : ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ 11 * Θ + 10 := by
    refine ⟨q * N ^ 10, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (pow_pos h_le_hyp_12796 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ val_fld_2864.le hN1 10) polynomial_rings_eq_lem_1442.le
    · push_cast
      rw [Real.log_mul polynomial_rings_eq_lem_1442.ne' (pow_ne_zero _ h_le_hyp_1950.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q := ⟨h_ne_zero_hyp_604.ne'⟩
  have h_lt_hyp_742 : (0 : ℝ) < Q := Nat.cast_pos.mpr h_ne_zero_hyp_604
  obtain ⟨Q₂, h_lt_hyp_440, hQ₂, h_step_hyp_36006⟩ : ∃ Q₂ : ℕ, 0 < Q₂ ∧ (Q : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      Real.log Q₂ ≤ 21 * Θ + 20 := by
    refine ⟨Q * N ^ 10, Nat.mul_pos h_ne_zero_hyp_604 (pow_pos h_le_hyp_12796 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ val_fld_2864.le hN1 10) h_lt_hyp_742.le
    · push_cast
      rw [Real.log_mul h_lt_hyp_742.ne' (pow_ne_zero _ h_le_hyp_1950.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q₂ := ⟨h_lt_hyp_440.ne'⟩
  have h_le_hyp_7830 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_le_hyp_948 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_le_hyp_7644 : (q₃ : ℝ) ≤ Q := h_le_hyp_13764.trans (le_trans (le_mul_of_one_le_right polynomial_rings_eq_lem_1442.le h_ne_zero_hyp_2010) hQ)
  have h_le_hyp_2480 : (q₃ : ℝ) ≤ Q₂ := h_le_hyp_7644.trans (le_trans (le_mul_of_one_le_right h_lt_hyp_742.le h_ne_zero_hyp_2010) hQ₂)
  have IsCoreArithmeticExistsPred54 : ∀ P : AbelianHeightsNs136, P.ConvexMeasureSitesNs2 m 0 (logDef_38 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.convex_measure_eq_lem_2594 h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₃ : ℝ) ≤ Q' → Real.log Q' ≤ Θ → ∃ ζ : ZmodLogZmodStruct w sc Q' f, ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (h_cont_hyp_150 Θ B x w sc h η (Fintype.card σ) m q₃ H.prime_val_lt_lem_2 H.step H.combinatorics_graph_le_lem_680 H.val_fld_6168 P hP).1 Q' h1 h2
  have h_step_hyp_15758 : ∀ P : AbelianHeightsNs136, P.ConvexMeasureSitesNs2 m 0 (logDef_38 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.convex_measure_eq_lem_2594 h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₃ : ℝ) ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.ConvexMeasureNs1206 sc Q' f) := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (h_cont_hyp_150 Θ B x w sc h η (Fintype.card σ) m q₃ H.prime_val_lt_lem_2 H.step H.combinatorics_graph_le_lem_680 H.val_fld_6168 P hP).2 Q' h1
      (h2.trans h_step_hyp_58010)
  have ha := H.core_arithmetic_le_lem_1480
  obtain ⟨ζ, hζ, h_step_hyp_47996⟩ := Y.sum_ne_zero_of_abs_lem
  suffices h_eq_hyp_322 : ∀ (am ar : σ → ℕ → ℝ → ℝ≥0),
      am = (fun α j μ => min ((a α).convex_measure_eq_lem_2594 h η j μ) (1 / 2)) →
      ar = (fun α j μ => (a α).convex_measure_eq_lem_2594 h η j μ - 1 / 2) →
      ∃ (h_step_hyp_55514 : ∀ α, ZmodLogZmodStruct w sc q (am α)) (h_step_hyp_50368 : ∀ α, ZmodLogZmodStruct w sc q₂ (ar α)),
        (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (h_step_hyp_55514 α)) ∧ (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (h_step_hyp_50368 α)) ∧
        MatrixLinearExpansionNs (ConvexMeasureNs1482.IsZmodZmodPropPred24 (1 / 2) (fun _ : σ => q₂) Y.y)
          (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50368 α).toConvexMeasureNs1988))
          ((e + ConvexMeasureNs1482.tendstoDef sc 9) * Real.sqrt (Fintype.card σ)) by
    exact h_eq_hyp_322 (fun α => (coreArithmeticDef_464 (a α) (1 / 2)).convex_measure_eq_lem_2594 h η) (fun α => (coreArithmeticDef_1882 (a α) (1 / 2)).convex_measure_eq_lem_2594 h η)
      (funext fun α => CoreArithmeticNs1202.core_arithmetic_eq_lem_17082 _ _ _ _) (funext fun α => CoreArithmeticNs1202.core_arithmetic_eq_lem_14854 _ _ _ _)
  intro am ar ham matrix_linear_eq_zero_lem_1486
  subst ham matrix_linear_eq_zero_lem_1486
  choose h_step_hyp_55514 h_step_hyp_7920 using fun α => IsCoreArithmeticExistsPred54 _ (CoreArithmeticNs1202.core_arithmetic_eq_lem_5224 (ha α) (1 / 2)) _
    (CoreArithmeticNs1202.core_arithmetic_eq_lem_17082 (a α) (1 / 2) h η) q h_le_hyp_13764 hlq
  choose h_step_hyp_50368 h_step_hyp_28466 using fun α => IsCoreArithmeticExistsPred54 _ (CoreArithmeticNs1202.core_arithmetic_eq_lem_20626 (ha α) (1 / 2)) _
    (CoreArithmeticNs1202.core_arithmetic_eq_lem_14854 (a α) (1 / 2) h η) q₂ h_le_hyp_13160 h_step_hyp_17102
  choose h_step_hyp_38028 h_step_hyp_43496 using fun α => IsCoreArithmeticExistsPred54 _ (CoreArithmeticNs1202.core_arithmetic_eq_lem_20626 (ha α) (1 / 2)) _
    (CoreArithmeticNs1202.core_arithmetic_eq_lem_14854 (a α) (1 / 2) h η) q h_le_hyp_13764 hlq
  choose h_step_hyp_44986 h_step_hyp_25536 using fun α => IsCoreArithmeticExistsPred54 _ (CoreArithmeticNs1202.core_arithmetic_eq_lem_21402 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
    (CoreArithmeticNs1202.core_arithmetic_eq_lem_23444 (1 / 2) (a α) h η) q h_le_hyp_13764 hlq
  choose h_step_hyp_16724 h_step_hyp_48780 using fun α => IsCoreArithmeticExistsPred54 _ (CoreArithmeticNs1202.core_arithmetic_eq_lem_12646 (ha α) (CoreArithmeticNs1202.core_arithmetic_eq_lem_5224 (ha α) (1 / 2))) _
    (CoreArithmeticNs1202.core_arithmetic_eq_lem_19174 (a α) (1 / 2) h η) q h_le_hyp_13764 hlq
  choose h_step_hyp_49226 h_step_hyp_51512 using fun α => IsCoreArithmeticExistsPred54 _ (CoreArithmeticNs1202.core_arithmetic_eq_lem_12646 (ha α) (CoreArithmeticNs1202.core_arithmetic_eq_lem_20626 (ha α) (1 / 2))) _
    (CoreArithmeticNs1202.core_arithmetic_eq_lem_10536 (a α) (1 / 2) h η) q h_le_hyp_13764 hlq
  have h_le_hyp_4180 := fun α => And.intro (h_step_hyp_15758 _ (ha α) _ rfl Q h_le_hyp_7644 h_le_hyp_7830)
    (And.intro (h_step_hyp_15758 _ (CoreArithmeticNs1202.core_arithmetic_eq_lem_5224 (ha α) (1 / 2)) _ (CoreArithmeticNs1202.core_arithmetic_eq_lem_17082 (a α) (1 / 2) h η) Q h_le_hyp_7644 h_le_hyp_7830)
      (h_step_hyp_15758 _ (CoreArithmeticNs1202.core_arithmetic_eq_lem_20626 (ha α) (1 / 2)) _ (CoreArithmeticNs1202.core_arithmetic_eq_lem_14854 (a α) (1 / 2) h η) Q h_le_hyp_7644 h_le_hyp_7830))
  have h_eq_hyp_2090 := fun α => And.intro
    (h_step_hyp_15758 _ (CoreArithmeticNs1202.core_arithmetic_eq_lem_21402 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
      (CoreArithmeticNs1202.core_arithmetic_eq_lem_23444 (1 / 2) (a α) h η) Q h_le_hyp_7644 h_le_hyp_7830)
    (And.intro (h_step_hyp_15758 _ (CoreArithmeticNs1202.core_arithmetic_eq_lem_12646 (ha α) (CoreArithmeticNs1202.core_arithmetic_eq_lem_5224 (ha α) (1 / 2))) _
        (CoreArithmeticNs1202.core_arithmetic_eq_lem_19174 (a α) (1 / 2) h η) Q h_le_hyp_7644 h_le_hyp_7830)
      (h_step_hyp_15758 _ (CoreArithmeticNs1202.core_arithmetic_eq_lem_12646 (ha α) (CoreArithmeticNs1202.core_arithmetic_eq_lem_20626 (ha α) (1 / 2))) _
        (CoreArithmeticNs1202.core_arithmetic_eq_lem_10536 (a α) (1 / 2) h η) Q h_le_hyp_7644 h_le_hyp_7830))
  have h_eq_hyp_4016 := fun α => h_step_hyp_15758 _ (CoreArithmeticNs1202.core_arithmetic_eq_lem_5224 (ha α) (1 / 2)) _
    (CoreArithmeticNs1202.core_arithmetic_eq_lem_17082 (a α) (1 / 2) h η) Q₂ h_le_hyp_2480 h_log_le_hyp_948
  have h_le_hyp_7072 : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) sc.artin_galois_le_lem_1846
    norm_num at h1 ⊢
    linarith
  have hsplit := ConvexMeasureNs1482.card_le_lem_336 (w := w) (sc := sc) (q := fun _ : σ => q) (q' := fun _ : σ => q₂)
    (Q := fun _ : σ => Q) (a := fun α => (a α).convex_measure_eq_lem_2594 h η) (θ := 1 / 2) h_le_hyp_7072 (by norm_num) h_step_hyp_56632 h_step_hyp_59844
    ζ h_step_hyp_55514 h_step_hyp_50368 h_step_hyp_38028 hζ h_step_hyp_7920 h_step_hyp_28466 h_step_hyp_43496 h_step_hyp_44986 h_step_hyp_16724 h_step_hyp_49226 h_step_hyp_25536 h_step_hyp_48780 h_step_hyp_51512 (fun _ => h_le_hyp_3928) (fun _ => hQ) (fun _ => h_le_hyp_7830)
    h_le_hyp_4180 h_eq_hyp_2090 (fun _ : σ => Q₂) (fun _ => hQ₂) (fun _ => h_log_le_hyp_948) h_eq_hyp_4016
  have h_eq_hyp_6100 := ConvexMeasureNs1482.MatrixLinearExpansionNs.IsZmodZmodPropPred24 (q' := fun _ : σ => q₂) (1 / 2) h_step_hyp_47996
  have h_sum_hyp_8 : ConvexMeasureNs1482.convexMeasureDef_656 sc ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
    unfold ConvexMeasureNs1482.convexMeasureDef_656 ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hs : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  refine ⟨h_step_hyp_55514, h_step_hyp_50368, h_step_hyp_7920, h_step_hyp_28466, fun X hX => ?_⟩
  refine (dist_triangle _ ((ConvexMeasureNs1482.IsZmodZmodPropPred24 (1 / 2) (fun _ : σ => q₂) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)).Y X) _).trans
    ((add_le_add (h_eq_hyp_6100 X hX) (hsplit X hX)).trans ?_)
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h_sum_hyp_8 hs)

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678
