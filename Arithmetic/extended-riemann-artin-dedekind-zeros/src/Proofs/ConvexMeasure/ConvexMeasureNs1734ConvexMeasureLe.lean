module

public import Proofs.ConvexMeasure.ConvexMeasureNs598SqrtAbsLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs2200

set_option maxHeartbeats 800000 in
theorem convex_measure_le_lem_3924 (hS : IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε S S₁ h_step_hyp_30626 : ℝ}
    (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    ConvexMeasureNs1330 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (e.matrix_linear_prop_lem_860 a q α) ∧ Real.log (q α) ≤ z ∧ Real.log (e.matrix_linear_prop_lem_860 a q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → h_step_hyp_30626 ≤ (sc.T)⁻¹ → R ≤ S₁ / 2 → (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 →
    Real.log S₁ ≤ Θ → 1 ≤ Fintype.card σ →
    (∀ v v', (a : ℤ) * (ν v - ν v') + 1 ≠ 0) → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.matrix_linear_prop_lem_860 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (s : AbelianHeightsNs16 w sc h η (convexMeasureDef_650 A f) q D R o ε) (R' : ℕ),
      (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤ R' →
      (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6) →
    ∀ (X₀ : towerBound → Box q), MatrixLinearNs1134 X₀ → ∀ (hasDerivDef_8 : Fin k → w.A.M.F) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (hasDerivDef_8 v) R'),
      (∀ v, dist (hasDerivDef_8 v) (t • (e.IsLogNeZeroPred (ν v) s.y).Y X₀) ≤ t * (o + 3 * h_step_hyp_30626) + 4) →
      (∀ v, norm_integral_eq_of_measurable_lem (hasDerivDef_8 v) ≤ t * (Real.sqrt (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_650 A f))) +
          (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ))) ∧
      lam * (Real.sqrt (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f))) -
          (ε + Θ ^ c₀ * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc))) * Real.sqrt (Fintype.card σ : ℝ)) ≤
        norm_integral_eq_of_measurable_lem ((injDef_72 hH.inj hasDerivDef_8 R' hz).matrixLinearDef_38.convex_measure_eq_lem_120 ((1 : ℚ), 0)) := by
  obtain ⟨artinGaloisDef_324, hI⟩ := card_le_lem_892 hS
  refine ⟨artinGaloisDef_324 + 2, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_hyp_49496 h_step_hyp_52674 h_step_hyp_13740 h_step_hyp_22820 h_step_hyp_53446 e f A q iq a h_step_hyp_47164 k ν Hn J ϖ lam t D R o ε S S₁ h_step_hyp_30626
    hH h_le_hyp_8786 h_tendsto_hyp_58 hSup hlo h_mem_hyp_3974 hqz matrix_linear_eq_lem_13028 h_ne_zero_hyp_434 h_le_hyp_6188 h_step_hyp_57702 h_step_hyp_12692 h_step_hyp_49210 h_eq_hyp_2206 hδr hRS val_fld_1746 h_mem_hyp_3828 h_step_hyp_37178 hM1 matrix_linear_exists_lem_288 h_le_hyp_1724 ho hε0 prop_fld_734
    h_le_hyp_872 h_step_hyp_49896 h_step_hyp_3952 hU s R' h_le_hyp_4870 h_le_hyp_972 X₀ h_step_hyp_40824 hasDerivDef_8 hzI h_diff_hyp_86
  classical
  have hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hH.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
  have ht : sc.T ≤ (t : ℝ) := h_mem_hyp_1064.trans h_tendsto_hyp_58
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by linarith
  have h_ne_zero_hyp_1770 : (0 : ℝ≥0) < t := by exact_mod_cast matrix_linear_exists_lem_1318
  have core_arithmetic_exists_lem_758 : 0 < k := by have := hH.artin_galois_le_lem_1336; omega
  have h_le_hyp_13224 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have h_step_hyp_40234 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt h_le_hyp_13224
  have h_sqrt_hyp_16 : Real.sqrt (Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt (by positivity)
  set s2 : ℝ := sc.T ^ (-(1 / 2 : ℝ)) with det_eq_lem_132
  have h_le_hyp_12886 : 0 ≤ s2 := by positivity
  have h_step_hyp_11604 : s2 ^ 2 = sc.T⁻¹ := by
    rw [det_eq_lem_132, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num [Real.rpow_neg_one]
  have h_le_hyp_11280 : 100 * s2 ≤ o₁ sc := ConvexMeasureNs598.convex_measure_le_lem_138 hT
  have h_le_hyp_7190 : 0 ≤ o₁ sc := by unfold o₁ ConvexMeasureNs1482.tendstoDef; positivity
  have h_le_hyp_5978 : o₁ sc ≤ 1 := by
    unfold o₁ ConvexMeasureNs1482.tendstoDef; exact Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have h_sqrt_le_hyp_112 : o₁ sc ≤ Real.sqrt (o₁ sc) := by
    have h1 := Real.sqrt_le_sqrt h_le_hyp_5978
    rw [Real.sqrt_one] at h1
    calc o₁ sc = Real.sqrt (o₁ sc) * Real.sqrt (o₁ sc) := (Real.mul_self_sqrt h_le_hyp_7190).symm
      _ ≤ Real.sqrt (o₁ sc) * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (o₁ sc) := mul_one _
  have habs : 300 * sc.T⁻¹ ≤ o₁ sc := convex_measure_le_lem_338 hT le_rfl
  have h_le_hyp_8026 : 0 ≤ sc.T⁻¹ := by positivity
  have h_step_hyp_8450 : (t : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ val_fld_2864 ht
  have h_le_hyp_4288 : 0 ≤ (t : ℝ)⁻¹ := by positivity
  have h_ne_hyp_304 : (t : ℝ) * (t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ matrix_linear_exists_lem_1318.ne'
  have h_step_hyp_29554 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) matrix_linear_eq_lem_13028) h_ne_zero_hyp_434
  have h_step_hyp_58010 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_card_le_hyp_298 : (Fintype.card σ : ℝ) ≤ sc.T := h_step_hyp_29554.trans h_step_hyp_58010
  have h_sqrt_hyp_58 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ 1 := by
    have h1 : (Real.sqrt (Fintype.card σ : ℝ) * s2) ^ 2 ≤ 1 := by
      rw [mul_pow, h_sqrt_hyp_16, h_step_hyp_11604, ← div_eq_mul_inv, div_le_one val_fld_2864]; exact h_card_le_hyp_298
    by_contra hc
    push_neg at hc
    have h2 := mul_lt_mul'' hc hc zero_le_one zero_le_one
    rw [sq] at h1
    linarith
  have h_sqrt_card_le_hyp : (Fintype.card σ : ℝ) * sc.T⁻¹ ≤ Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    have h1 : (Fintype.card σ : ℝ) * sc.T⁻¹ = (Real.sqrt (Fintype.card σ : ℝ) * s2) ^ 2 := by
      rw [mul_pow, h_sqrt_hyp_16, h_step_hyp_11604]
    rw [h1, sq]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) h_le_hyp_12886) h_sqrt_hyp_58
  have h_val_lt_hyp := ConvexMeasureNs598.sqrt_le_of_log_lem_2 hH.combinatorics_graph_le_lem_480 hH.val_fld_5384 hH.prop_fld_518
  have hPl := ConvexMeasureNs598.card_le_lem_278 e
  have h_sqrt_hyp_38 : Real.sqrt (2 * Fintype.card Pl : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_le_sqrt hPl

  have h_eq_hyp_1128 := fun v => ConvexMeasureNs598.convex_measure_prop_of_card_lem_20 hH ht h_le_hyp_13224 ho hδr s X₀ h_step_hyp_40824 hasDerivDef_8 h_diff_hyp_86 v
  have h_ne_zero_hyp_280 := hH.nodes ⟨0, core_arithmetic_exists_lem_758⟩
  set wi : ℤ := ν ⟨0, core_arithmetic_exists_lem_758⟩ with hwi
  have h_step_hyp_28534 : 0 ≤ wi := by have := h_ne_zero_hyp_280.1; omega
  have h_le_hyp_1316 : (wi : ℝ) ≤ Hn := h_ne_zero_hyp_280.2
  have h_le_hyp_3378 : (1 : ℝ) ≤ Hn := le_trans (by exact_mod_cast h_ne_zero_hyp_280.1) h_le_hyp_1316
  have h_step_hyp_29500 : ArtinGaloisStruct162 a ν Hn wi := ⟨h_step_hyp_28534, h_le_hyp_1316, fun v => matrix_linear_exists_lem_288 _ v⟩
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) h_le_hyp_8786.polynomial_rings_le_lem_1844
  have h_mem_hyp_2814 : h * sc.T ≤ sc.G :=
    le_trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822) (by omega)) h_le_hyp_8786.prop_fld_2206
  have h_step_hyp_47444 : sc.T ≤ sc.G := le_trans (le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740) h_mem_hyp_2814
  have h_step_hyp_47188 : h ≤ sc.G := le_trans (le_mul_of_one_le_right (by linarith) val_fld_5822) h_mem_hyp_2814
  have h_le_hyp_7066 : (t : ℝ) ≤ sc.G := hH.matrix_linear_le_lem_810.trans h_step_hyp_47188
  have h_le_hyp_13034 : (10 : ℝ) ≤ sc.G :=
    le_trans (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 5000 ≠ 0)) hT.1) h_step_hyp_47444
  have val_fld_4290 : (1000 : ℝ) ≤ sc.G ^ 3 := by
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) h_le_hyp_13034 3
  have val_fld_3692 : 1000 * sc.G ^ 2 ≤ sc.G ^ 5 := by
    have : sc.G ^ 5 = sc.G ^ 2 * sc.G ^ 3 := by ring
    rw [this, mul_comm (1000 : ℝ)]; exact mul_le_mul_of_nonneg_left val_fld_4290 (sq_nonneg _)
  set R'' : ℕ := ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 with hR''
  have h_ne_zero_hyp_2074 : 0 ≤ (t : ℝ) * sc.G ^ 5 := by positivity
  have h_le_hyp_6230 : (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' := by
    rw [hR'']; push_cast; linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have h_le_hyp_14676 : (R'' : ℝ) ≤ t * sc.G ^ 5 + 3 := by
    rw [hR'']; push_cast; linarith [Nat.ceil_lt_add_one h_ne_zero_hyp_2074]
  have h_le_hyp_3486 : (R'' : ℝ) ≤ sc.G ^ 7 := by
    have core_arithmetic_eq_lem_23628 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_7066 (by positivity : (0 : ℝ) ≤ sc.G ^ 5)
      calc (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 := this
        _ = sc.G ^ 6 := by ring
    have h_le_hyp_5506 : (1 : ℝ) ≤ sc.G ^ 6 := one_le_pow₀ (by linarith)
    have h7 : sc.G ^ 7 = sc.G * sc.G ^ 6 := by ring
    have h_dvd_hyp_98 : 10 * sc.G ^ 6 ≤ sc.G * sc.G ^ 6 := mul_le_mul_of_nonneg_right h_le_hyp_13034 (by positivity)
    linarith
  have h_le_hyp_11862 : sc.G ^ 5 ≤ (R'' : ℝ) / t := by
    rw [le_div_iff₀ matrix_linear_exists_lem_1318]; linarith
  have h_log_le_hyp_1024 : (3 : ℝ) ≤ Real.log sc.T := by
    have h1 := Real.log_le_log (by positivity) hT.1
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have h_le_hyp_2042 : (3 : ℝ) ≤ Θ := h_log_le_hyp_1024.trans h_le_hyp_8786.log_le_lem_1572
  have prop_fld_1586 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) h_le_hyp_8786.prop_fld_1010
  have h_sqrt_hyp : Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T :=
    (ConvexMeasureNs598.sqrt_le_lem_180 h_le_hyp_13224).trans h_card_le_hyp_298
  have h_card_le_hyp_332 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) * z := one_le_mul_of_one_le_of_one_le h_le_hyp_13224 matrix_linear_eq_lem_13028
  have h_sqrt_hyp_2 : Real.sqrt ((Fintype.card σ : ℝ) * z) ≤ sc.T :=
    (ConvexMeasureNs598.sqrt_le_lem_180 h_card_le_hyp_332).trans (h_ne_zero_hyp_434.trans h_step_hyp_58010)
  have h_log_le_hyp_1036 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_step_hyp_16080 : R ≤ Θ * Real.sqrt (Fintype.card σ : ℝ) := by
    rwa [div_le_iff₀ (by linarith)] at h_step_hyp_12692
  have h_eq_hyp_6070 : R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 := by
    have a1 : Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T * sc.T :=
      mul_le_mul prop_fld_1586 h_sqrt_hyp (Real.sqrt_nonneg _) val_fld_2864.le
    have a2 : Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ sc.T * sc.T :=
      mul_le_mul h_sqrt_hyp_2 (h_step_hyp_37178.trans prop_fld_1586) h_log_le_hyp_1036 val_fld_2864.le
    have a3 : sc.T * sc.T ≤ sc.G ^ 2 := by rw [sq]; exact mul_le_mul h_step_hyp_47444 h_step_hyp_47444 val_fld_2864.le (by linarith)
    have polynomial_rings_le_lem_1128 : (1 : ℝ) ≤ sc.G ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have h_le_hyp_172 : (R' : ℝ) ≤ R'' := by
    have := mul_le_mul_of_nonneg_left h_eq_hyp_6070 matrix_linear_exists_lem_1318.le
    linarith
  have h_le_hyp_282 : R' ≤ R'' := by exact_mod_cast h_le_hyp_172

  have h_eq_hyp_2992 : R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ (R' : ℝ) / t := by
    rw [le_div_iff₀ matrix_linear_exists_lem_1318]; linarith
  have hyR : ∀ v, WittSubspaceNs982 (e.IsLogNeZeroPred (ν v) s.y) ((R' : ℝ) / t) (o + 3 * h_step_hyp_30626) := fun v =>
    ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2154.convex_measure_prop_lem_376 (convex_measure_prop_lem_578 (log_sqrt_card_prop_lem e (ν v) h_eq_hyp_2206 (fun α => (hqz α).2.1) matrix_linear_eq_lem_13028 val_fld_1746 hRS h_mem_hyp_3828 s.rat)) h_eq_hyp_2992
  set o' : ℝ := o + 3 * h_step_hyp_30626 + (Fintype.card σ + 3) / sc.T with ho'
  have h_le_hyp_13126 : o + 3 * h_step_hyp_30626 ≤ o' := by rw [ho']; have : 0 ≤ ((Fintype.card σ : ℝ) + 3) / sc.T := by positivity
                                                            linarith
  have h_le_hyp_12680 : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) h_eq_hyp_2206.prop_fld_2148
  have prop_fld_1244 : 0 ≤ h_step_hyp_30626 := le_trans (by positivity) h_eq_hyp_2206.prop_fld_1112
  have h_card_le_hyp_102 : ((Fintype.card σ : ℝ) + 3) / sc.T ≤ o' := by rw [ho']; linarith
  have hy : ∀ v, WittSubspaceNs982 (e.IsLogNeZeroPred (ν v) s.y) ((R' : ℝ) / t) o' := fun v => ConvexMeasureNs598.convex_measure_prop_lem_1114 (hyR v) h_le_hyp_13126
  have h_step_hyp_61504 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (R'' : ℝ) / t := by
    have mvpoly_poly_eq_lem_1986 : sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left (h_card_le_hyp_298.trans h_step_hyp_47444) (by linarith)
    have polynomial_rings_eq_lem_4406 : Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ sc.G * sc.G :=
      mul_le_mul (h_sqrt_hyp.trans h_step_hyp_47444) ((by linarith [Real.log_le_sub_one_of_pos val_fld_2864] : Real.log sc.T ≤ sc.T).trans h_step_hyp_47444)
        h_log_le_hyp_614 (by linarith)
    have polynomial_rings_le_lem_1128 : (1 : ℝ) ≤ sc.G ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have hy' : ∀ v, WittSubspaceNs982 (e.IsLogNeZeroPred (ν v) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)) ((R'' : ℝ) / t) o' := fun v =>
    ConvexMeasureNs598.convex_measure_prop_lem_1114 (ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2154.convex_measure_prop_lem_376 (log_sqrt_card_eq_lem e s.ζ s.good (ν v) hT h_step_hyp_29554) h_step_hyp_61504) h_card_le_hyp_102
  obtain ⟨X, hX, -⟩ := sum_eq_zero_of_submodule_card_lem (Box (e.matrix_linear_prop_lem_860 a q)) h_step_hyp_40824.1
  have h_le_hyp_7124 := convex_measure_prop_of_inj_lem_30 hH.inj hH.convex_measure_eq_zero_lem_160 wi core_arithmetic_exists_lem_758 h_step_hyp_29500.2.2 h_ne_zero_hyp_1770 h_le_hyp_282 hy hy' s.sum_ne_zero_of_abs_lem X hX
  have hcell : ∀ α, ∃ ζ : ZmodLogZmodStruct w sc (e.matrix_linear_prop_lem_860 a q α) ((convexMeasureDef_336 e h η lam A f α).convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro α
    refine (hSup _ (convex_measure_prop_lem_1672 hH α)).2 (e.matrix_linear_prop_lem_860 a q α) ?_ ?_
    · have := (hqz α).1
      have : 0 ≤ (c : ℝ) * Real.log sc.T := by positivity
      linarith
    · have h1 := (hqz α).2.2
      have h2 := h_step_hyp_3952 α
      have h3 : 0 ≤ Real.log (q α) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      have h4 : 0 ≤ Real.log Hn := Real.log_nonneg h_le_hyp_3378
      have h5 : 0 ≤ (c : ℝ) * Real.log sc.T := by positivity
      linarith
  choose ζ' hζ' using hcell
  have h_mem_hyp_3966 : (artinGaloisDef_324 : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : artinGaloisDef_324 + 1 ≤ c)
  have h_log_le_hyp_944 : (artinGaloisDef_324 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by linarith) h_log_le_hyp_614
  have h_step_hyp_25696 : ∀ α, zc + artinGaloisDef_324 * Real.log sc.T ≤ Real.log (q α) ∧ zc + artinGaloisDef_324 * Real.log sc.T ≤ Real.log (e.matrix_linear_prop_lem_860 a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.matrix_linear_prop_lem_860 a q α) ≤ z := by
    intro α
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_lt_hyp_66 : (0 : ℝ) < e.matrix_linear_prop_lem_860 a q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hqa : Real.log (e.matrix_linear_prop_lem_860 a q α) ≤ Real.log 2 + Real.log (q α) := by
      rw [← Real.log_mul (by norm_num) polynomial_rings_eq_lem_1442.ne']
      exact Real.log_le_log h_lt_hyp_66 (by exact_mod_cast ConvexMeasureNs598.convex_measure_le_lem_1592 e hH.artin_galois_le_lem_954 q α)
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ Real.log sc.T := by linarith [Real.log_two_lt_d9, h_log_le_hyp_1024]
    have h1 := (hqz α).1
    have h2 : ((artinGaloisDef_324 : ℝ) + 1) * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right h_mem_hyp_3966 h_log_le_hyp_614
    exact ⟨by linarith, by linarith, (hqz α).2.1, (hqz α).2.2⟩
  have h_step_hyp_29134 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + artinGaloisDef_324 * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + artinGaloisDef_324 * Real.log sc.T ≤ Real.log (e.matrix_linear_prop_lem_860 a q α) := fun α =>
    ⟨by linarith [(h_le_hyp_872 α).1], by linarith [(h_le_hyp_872 α).2]⟩
  have h_log_le_hyp_622 : ∀ α, 20 * Θ + artinGaloisDef_324 * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [h_step_hyp_3952 α]
  have h_le_hyp_2722 : sc.T ^ artinGaloisDef_324 ≤ (t : ℝ) := le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) h_tendsto_hyp_58
  have h_eq_hyp_6382 : ConvexMeasureNs1330 artinGaloisDef_324 Θ sc h η (Fintype.card σ) := ConvexMeasureNs1330.mono (by omega) h_le_hyp_8786
  have hId := hI hH h_eq_hyp_6382 h_le_hyp_2722 h_le_hyp_6188 hSup h_step_hyp_29500 h_le_hyp_6230 h_le_hyp_3486 h_step_hyp_25696 h_ne_zero_hyp_434 hlo h_mem_hyp_3974 h_step_hyp_29134 h_step_hyp_49896 h_log_le_hyp_622 hU hM1 s.ζ ζ' s.good hζ' X hX

  have h_step_hyp_57098 : PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f)) =
      ∑ α, sumIntegralDef sc.n ((convexMeasureDef_336 e h η lam A f α).convex_measure_eq_lem_2594 h η) ((convexMeasureDef_336 e h η lam A f α).convex_measure_eq_lem_2594 h η) := rfl
  have h_sqrt_hyp_68 : Real.sqrt (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f))) ≤
      norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y X) + Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    have h1 := (abs_le.1 (ConvexMeasureNs598.card_abs_le_of_zmod_lem_6 hζ' hX)).1
    apply ConvexMeasureNs598.sqrt_le_lem_134 (convex_measure_eq_zero_lem_728 _) (by positivity)
    rw [mul_pow, h_sqrt_hyp_16, h_step_hyp_11604, h_step_hyp_57098]
    have : (Fintype.card σ : ℝ) * (1 / sc.T) = Fintype.card σ * sc.T⁻¹ := by ring
    linarith
  set pt : ℤ × ℤ := ((a : ℤ) * wi + 1, (a : ℤ)) with h_step_hyp_26048
  have polynomial_rings_lt_lem_106 : 1 ≤ a := hH.convex_measure_eq_zero_lem_160.1
  have h_step_hyp_42188 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : ((a : ℤ) : ℚ) = 0 := by simpa [h_step_hyp_26048] using congrArg Prod.snd h0
    have h2 : (a : ℤ) = 0 := by exact_mod_cast h1
    omega
  have h_ne_zero_hyp_354 : norm_integral_eq_of_measurable_lem ((e.injDef_16 hH.inj wi t R' hH.convex_measure_eq_zero_lem_160 s.y).Y X) ≤
      norm_integral_eq_of_measurable_lem ((polynomial_rings_mem_of_has_deriv_deriv_lem hH.inj pt t R' (fun v => e.IsLogNeZeroPred (ν v) s.y)).Y fun o => e.ex a wi (X o)) + Real.sqrt (2 * Fintype.card Pl) * ϖ :=
    ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs440.core_arithmetic_prop_of_log_inj_lem_2 hH.convex_measure_eq_zero_lem_160 hH.artin_galois_le_lem_954 h_step_hyp_28534 h_le_hyp_1316 h_le_hyp_3378 hH.combinatorics_graph_le_lem_480 hH.abelian_heights_eq_lem_3072 hH.val_fld_5384
    hH.prop_fld_518 hH.inj t R' s.y X hX
  have h_supp_mem_hyp_54 := matrix_linear_eq_lem_6050 (polynomial_rings_mem_of_has_deriv_deriv_lem hH.inj pt t R' (fun v => e.IsLogNeZeroPred (ν v) s.y)) (fun o => e.ex a wi (X o)) X₀
    (convex_measure_eq_lem_5558 (e.convex_measure_prop_lem_310 hH.convex_measure_eq_zero_lem_160 wi) X hX) h_step_hyp_40824
  have h_mem_hyp_2336 : ((k : ℝ) * t) * norm_integral_eq_of_measurable_lem ((polynomial_rings_mem_of_has_deriv_deriv_lem hH.inj pt t R' (fun v => e.IsLogNeZeroPred (ν v) s.y)).Y X₀) ≤
      norm_integral_eq_of_measurable_lem ((injDef_34 hH.inj t R' (fun v => e.IsLogNeZeroPred (ν v) s.y) X₀).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    change ((k : ℝ) * t) * norm_integral_eq_of_measurable_lem (((k : ℝ≥0) * t)⁻¹ •
      ((injDef_34 hH.inj t R' (fun v => e.IsLogNeZeroPred (ν v) s.y) X₀).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254) ≤ _
    rw [convex_measure_eq_lem_6884]
    have core_arithmetic_eq_lem_17526 : ((k : ℝ) * t) ≠ 0 := by positivity
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ core_arithmetic_eq_lem_17526, one_mul]
    exact FilteredRingGrading.matrix_linear_le_lem_668 (convex_measure_eq_lem_2252 w.A) _
  have h_abs_hyp_36 : ∀ v, dist (hasDerivDef_8 v) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (e.IsLogNeZeroPred (ν v) s.y).Y X₀)) ≤ 3 * (t * (o + 3 * h_step_hyp_30626)) + 5 := by
    intro v
    obtain ⟨u, hu, hdu⟩ := hyR v X₀ h_step_hyp_40824
    have h1 := ArtinDedekindLSeries.ConvexMeasureNs362.ConvexMeasureNs1118.convex_measure_le_lem_3130 h_ne_zero_hyp_1770 hu hdu
    have h2 := h_diff_hyp_86 v
    linarith [dist_triangle (hasDerivDef_8 v) (t • (e.IsLogNeZeroPred (ν v) s.y).Y X₀) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (e.IsLogNeZeroPred (ν v) s.y).Y X₀))]
  have hdist : dist ((injDef_72 hH.inj hasDerivDef_8 R' hzI).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((injDef_34 hH.inj t R' (fun v => e.IsLogNeZeroPred (ν v) s.y) X₀).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤
      ∑ v, dist (hasDerivDef_8 v) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (e.IsLogNeZeroPred (ν v) s.y).Y X₀)) :=
    ConvexMeasureNs2026.sum_le_lem_754 (injDef_72 hH.inj hasDerivDef_8 R' hzI) (injDef_34 hH.inj t R' (fun v => e.IsLogNeZeroPred (ν v) s.y) X₀) rfl _ h_step_hyp_42188
  have hsum : ∑ v, dist (hasDerivDef_8 v) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (e.IsLogNeZeroPred (ν v) s.y).Y X₀)) ≤ k * (3 * (t * (o + 3 * h_step_hyp_30626)) + 5) := by
    refine (Finset.sum_le_sum fun v _ => h_abs_hyp_36 v).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfeq : norm_integral_eq_of_measurable_lem ((injDef_72 hH.inj hasDerivDef_8 R' hzI).matrixLinearDef_38.convex_measure_eq_lem_120 ((1 : ℚ), 0)) =
      norm_integral_eq_of_measurable_lem ((injDef_72 hH.inj hasDerivDef_8 R' hzI).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    rw [(injDef_72 hH.inj hasDerivDef_8 R' hzI).matrixLinearDef_38.convex_measure_eq_lem_5304 (p := ((1 : ℚ), 0)) (by simp),
      (injDef_72 hH.inj hasDerivDef_8 R' hzI).matrixLinearDef_38.convex_measure_eq_lem_5304 (p := ((pt.1 : ℚ), (pt.2 : ℚ))) h_step_hyp_42188]
  have h_step_hyp_26934 := ConvexMeasureNs598.convex_measure_le_lem_2176 ((injDef_34 hH.inj t R' (fun v => e.IsLogNeZeroPred (ν v) s.y) X₀).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
    ((injDef_72 hH.inj hasDerivDef_8 R' hzI).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
  rw [dist_comm] at h_step_hyp_26934
  have hc1 := ConvexMeasureNs598.convex_measure_le_lem_2176 ((e.injDef_16 hH.inj wi t R'' hH.convex_measure_eq_zero_lem_160 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)).Y X)
    ((e.injDef_16 hH.inj wi t R' hH.convex_measure_eq_zero_lem_160 s.y).Y X)
  rw [dist_comm] at hc1
  have norm_le_lem_26 := ConvexMeasureNs598.convex_measure_le_lem_2176 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y X)
    ((e.injDef_16 hH.inj wi t R'' hH.convex_measure_eq_zero_lem_160 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)).Y X)
  rw [dist_comm] at norm_le_lem_26

  have h_ne_zero_hyp_604 : 0 ≤ (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) := by
    have : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.val_fld_6058.le _
    positivity
  have h_sqrt_card_eq_hyp_2 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have f1 : Real.sqrt (2 * Fintype.card Pl) * ϖ ≤ Real.sqrt (Fintype.card σ : ℝ) * ϖ :=
    mul_le_mul_of_nonneg_right h_sqrt_hyp_38 hH.prop_fld_518
  have f2 : Real.sqrt (Fintype.card σ : ℝ) * ϖ ≤ Real.sqrt (Fintype.card σ : ℝ) * (2 * Real.sqrt ϖ) :=
    mul_le_mul_of_nonneg_left h_val_lt_hyp h_sqrt_card_eq_hyp_2
  have finrank_lt_lem_40 : sc.T⁻¹ ≤ (Fintype.card σ : ℝ) * sc.T⁻¹ := le_mul_of_one_le_left h_le_hyp_8026 h_le_hyp_13224
  have linear_recurrence_eq_lem_228 : ((Fintype.card σ : ℝ) + 3) / sc.T = (Fintype.card σ : ℝ) * sc.T⁻¹ + 3 * sc.T⁻¹ := by
    rw [div_eq_mul_inv]; ring
  have linear_recurrence_eq_lem_836 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ Real.sqrt (Fintype.card σ : ℝ) * (o₁ sc / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) h_sqrt_card_eq_hyp_2
  have linear_recurrence_eq_lem_360 : Real.sqrt (Fintype.card σ : ℝ) * o₁ sc ≤ Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt (o₁ sc) :=
    mul_le_mul_of_nonneg_left h_sqrt_le_hyp_112 h_sqrt_card_eq_hyp_2
  have linear_recurrence_iff_lem_14 : Real.sqrt (o₁ sc) ≤ Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt (o₁ sc) :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) h_step_hyp_40234
  have matrix_linear_eq_zero_lem_944 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) * η ^ (1 / 4 : ℝ) :=
    mul_nonneg h_sqrt_card_eq_hyp_2 (Real.rpow_nonneg hH.val_fld_6058.le _)
  have h_eq_hyp_7168 : (1 : ℝ) ≤ Θ ^ artinGaloisDef_324 := one_le_pow₀ (by linarith)
  have core_arithmetic_eq_lem_2278 : Θ ^ artinGaloisDef_324 + 2 ≤ Θ ^ (artinGaloisDef_324 + 2) := by
    have h_le_hyp_4558 : 9 ≤ Θ ^ 2 := by have := mul_le_mul h_le_hyp_2042 h_le_hyp_2042 (by norm_num) (by linarith); rw [sq]; linarith
    have := mul_le_mul_of_nonneg_left h_le_hyp_4558 (by linarith : (0 : ℝ) ≤ Θ ^ artinGaloisDef_324)
    rw [pow_add]; linarith
  have core_arithmetic_eq_lem_20046 := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_2278 h_ne_zero_hyp_604
  have complex_analytic_eq_lem_314 : (10 : ℝ) / t = 10 * (t : ℝ)⁻¹ := div_eq_mul_inv _ _
  have h_eq_hyp_1466 := h_le_hyp_7124
  have hId' := hId
  have hC : Real.sqrt (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f))) -
      (ε + Θ ^ (artinGaloisDef_324 + 2) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc))) * Real.sqrt (Fintype.card σ : ℝ) ≤
      norm_integral_eq_of_measurable_lem ((polynomial_rings_mem_of_has_deriv_deriv_lem hH.inj pt t R' (fun v => e.IsLogNeZeroPred (ν v) s.y)).Y X₀) - (3 * (o + 3 * h_step_hyp_30626) + 5 * (t : ℝ)⁻¹) := by
    rw [ho'] at h_eq_hyp_1466
    rw [complex_analytic_eq_lem_314] at h_eq_hyp_1466
    rw [linear_recurrence_eq_lem_228] at h_eq_hyp_1466
    linarith only [h_sqrt_hyp_68, norm_le_lem_26, hId', hc1, h_eq_hyp_1466, h_ne_zero_hyp_354, h_supp_mem_hyp_54, f1, f2, finrank_lt_lem_40, h_sqrt_card_le_hyp, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944, core_arithmetic_eq_lem_20046, ho, hδr, h_step_hyp_8450,
      habs, h_le_hyp_11280, h_sqrt_le_hyp_112, h_le_hyp_8026, h_le_hyp_12886, h_le_hyp_7190]
  have h_le_hyp_11608 : 0 ≤ lam := by rw [hH.log_abs_sum_mem_lem_4]; positivity
  have hfin := mul_le_mul_of_nonneg_left hC h_le_hyp_11608
  have h_le_hyp_9356 : ∀ N : ℝ, lam * N = (k : ℝ) * t * N := fun N => by rw [hH.log_abs_sum_mem_lem_4]
  have val_fld_1682 := h_le_hyp_9356 (norm_integral_eq_of_measurable_lem ((polynomial_rings_mem_of_has_deriv_deriv_lem hH.inj pt t R' (fun v => e.IsLogNeZeroPred (ν v) s.y)).Y X₀))
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : lam * (3 * (o + 3 * h_step_hyp_30626) + 5 * (t : ℝ)⁻¹) = (k : ℝ) * (3 * (t * (o + 3 * h_step_hyp_30626)) + 5) := by
    rw [hH.log_abs_sum_mem_lem_4]; linear_combination (5 * (k : ℝ)) * h_ne_hyp_304
  refine ⟨h_eq_hyp_1128, ?_⟩
  linarith only [hfin, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170, hfeq, h_step_hyp_26934, hdist, hsum, h_mem_hyp_2336]

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734
