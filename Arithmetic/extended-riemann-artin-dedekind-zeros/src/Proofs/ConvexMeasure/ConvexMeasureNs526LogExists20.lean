module

public import Proofs.ConvexMeasure.CoreArithmeticNs872MatrixLinearNs1402
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmetic1774
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.ConvexMeasureNs526

theorem log_exists_lem_20 (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
  push_cast
  exact Real.log_pow 2 k

theorem combinatorics_graph_le_lem_3098 {T : ℝ} (hT : 0 < T) {a b n k : ℕ} (hab : a + 2 * n ≤ b)
    (hk : (k : ℝ) * Real.log T ≤ n) : ((2 ^ a : ℕ) : ℝ) * T ^ k ≤ ((2 ^ b : ℕ) : ℝ) := by
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : T ^ k ≤ (2 : ℝ) ^ (2 * n) := by
    rw [← Real.log_le_log_iff (pow_pos hT k) (by positivity : (0 : ℝ) < 2 ^ (2 * n)), Real.log_pow,
      Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 hn]
  push_cast
  calc (2 : ℝ) ^ a * T ^ k ≤ 2 ^ a * 2 ^ (2 * n) := by gcongr
    _ = 2 ^ (a + 2 * n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem convex_measure_le_lem_4322 {T Θ t τ : ℝ} (hΘ : 1 ≤ Θ) (prop_fld_1586 : Θ ^ 4 ≤ T) (matrix_linear_exists_lem_1318 : 0 ≤ t) (htT : t ≤ T)
    (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ Θ ^ 4 * (T ^ 4)⁻¹) : AnalyticZeroFree.artinGaloisDef_72 τ t ≤ 2 * T⁻¹ := by
  have hT : 1 ≤ T := le_trans (one_le_pow₀ hΘ) prop_fld_1586
  have val_fld_2864 : 0 < T := by linarith
  have h_ne_zero_hyp_318 : T ≠ 0 := val_fld_2864.ne'
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have ha : 0 < T / Θ := div_pos val_fld_2864 h_le_hyp_6660
  have h1 : τ ≤ ((T / Θ) ^ 4)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv]
    exact hτ
  have complex_analytic_lt_lem_12 : τ ^ ((3 : ℝ) / 4) ≤ ((T / Θ) ^ 3)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (((T / Θ) ^ 4)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_le_hyp_8702 h1 (by norm_num)
      _ = ((T / Θ) ^ 3)⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (T / Θ) 4, ← Real.rpow_mul ha.le,
          show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : ((T / Θ) ^ 3)⁻¹ ≤ (T ^ 2)⁻¹ := by
    rw [div_pow, inv_div, div_le_iff₀ (by positivity)]
    have e1 : (T ^ 2)⁻¹ * T ^ 3 = T := by
      field_simp
    rw [e1]
    nlinarith [pow_le_pow_right₀ hΘ (show 3 ≤ 4 by norm_num)]
  have h3 : τ * t ≤ (T ^ 2)⁻¹ := by
    calc τ * t ≤ Θ ^ 4 * (T ^ 4)⁻¹ * T := mul_le_mul hτ htT matrix_linear_exists_lem_1318 (by positivity)
      _ ≤ T * (T ^ 4)⁻¹ * T := by gcongr
      _ = (T ^ 2)⁻¹ := by
        field_simp
  have h4 : 3 * τ ^ ((3 : ℝ) / 4) + τ * t ≤ (2 * T⁻¹) ^ 2 := by
    have e2 : (2 * T⁻¹) ^ 2 = 4 * (T ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow]
      norm_num
    rw [e2]
    linarith
  unfold AnalyticZeroFree.artinGaloisDef_72
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * t) ≤ Real.sqrt ((2 * T⁻¹) ^ 2) := Real.sqrt_le_sqrt h4
    _ = 2 * T⁻¹ := Real.sqrt_sq (by positivity)

theorem convex_measure_exists_lem_280 {sc : AnalyticZeroFree.CoreArithmeticNs3364} {k : ℕ} (hk : k ≤ 9) : ConvexMeasureNs1482.tendstoDef sc k ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
  unfold ConvexMeasureNs1482.tendstoDef
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [sc.artin_galois_le_lem_1846])
  rw [neg_le_neg_iff]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.ConvexMeasureNs526

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200
set_option maxHeartbeats 800000 in
theorem exp_card_le_lem_4 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ : ℤ} {σ : Type} [Fintype σ]
      [DecidableEq σ] [Nonempty σ] {K P' P : σ → AbelianHeightsNs136} {e ex e₂ e₃ : ℕ} {D R o ε U δ δ₁ : ℝ}
      (θ : ℝ≥0) (u : ConvexMeasureNs1988 w (Box fun _ : σ => 2 ^ e)),
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (2 * Fintype.card σ) → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ h_step_hyp_47426 →
    m ≤ sc.n → (∀ α, (K α).ConvexMeasureSitesNs2 m k₀ (logDef_50 η)) → (∀ α, (P' α).ConvexMeasureSitesNs2 m k₀ (logDef_50 η)) →
    (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ (logDef_50 η)) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → (e : ℝ) * Real.log 2 ≤ h_step_hyp_47426 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 →
    3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 → ex + 2 * sc.n ≤ e → e₂ + 2 * sc.n ≤ e →
    e₃ + 4 * sc.n ≤ ex → e₃ + 4 * sc.n ≤ e₂ → m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e₃ * Real.log 2 →
    (∀ J : ∀ α, w.ConvexMeasureNs1206 sc (2 ^ e) (convexMeasureDef_770 h η K α),
      MatrixLinearExpansionNs u (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ε * Real.sqrt (Fintype.card σ))) →
    WittSubspaceNs42 u R D o → ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η K) u (3 * sc.n * Real.log sc.Y) U δ →
    (∀ ζ : ∀ α, ZmodLogZmodStruct w sc (2 ^ e₂) (convexMeasureDef_770 h η P' α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le IsZmodZmodEqPred20 u (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (δ₁ * Real.sqrt (Fintype.card σ))) →
    TensorLiouvilleNs16 u (sc.T ^ (1 / 1000 : ℝ)) 2 (sc.T)⁻¹ →
    Nonempty (ConvexMeasureStruct16 w sc h η σ θ K P e ex e₃ (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ))) (ε + η)
      (sc.T ^ (1 / 1000 : ℝ)) 22 (sc.T)⁻¹ (3 * sc.n * Real.log sc.Y) (U - Θ) (2 * δ + η) (2 * δ₁ + η)) := by
  obtain ⟨cs, hsa⟩ := log_zmod_le_lem_10
  obtain ⟨h_step_hyp_19470, hF⟩ := core_arithmetic_le_lem_4942 (cs + 1000)
  obtain ⟨h_step_hyp_47712, h_step_hyp_26762, hsup⟩ := log_exp_le_lem_120 hH
  refine ⟨max h_step_hyp_19470 h_step_hyp_47712, max h_step_hyp_26762 (cs + 1000), fun ce hce => ?_⟩
  obtain ⟨cf, hcf⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨matrix_linear_eq_lem_2250, hcu⟩ := hsup ce (le_of_max_le_right hce)
  refine ⟨cf + matrix_linear_eq_lem_2250 + (cs + 1000), ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η m k₀ σ _ _ _ K P' P e ex e₂ e₃ D R o ε U δ δ₁ θ u hx hst hk₀ hX hm hK hP' hP
    h_le_hyp_10488 h_step_hyp_16452 hKP h_step_hyp_32178 val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_14068 hR hD0 hD h_le_hyp_1724 ho he prop_fld_1244 hδ h_le_hyp_2888 hδ₁ hε0 hε hlo hex he₂ h_step_hyp_42932 h_step_hyp_42236 deriv_card_coeff_prop_lem
    h_step_hyp_47996 log_height_finrank_le_lem_62 h_step_hyp_46372 mvpoly_poly_ideal_exists_lem_42 absDef_164
  obtain ⟨h_step_hyp_56632, matrix_linear_eq_zero_lem_1192, -, -, -, -, h_eq_hyp_1778, h_eq_hyp_9408, h_step_hyp_2734, h_eq_hyp_1070⟩ :=
    hcf hx (MatrixLinearNs1402.mono hx (by omega) (le_max_right _ _) le_rfl hst)
  have h_eq_hyp_7104 := MatrixLinearNs1402.mono (c' := matrix_linear_eq_lem_2250) (C₀' := h_step_hyp_26762) hx (by omega) (le_max_left _ _) le_rfl hst
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hst.step.ge
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans h_eq_hyp_1070
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < h := by linarith
  have h_le_hyp_4022 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have hlh : ((cs + 1000 : ℕ) : ℝ) * Real.log sc.T ≤ Real.log h := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h_eq_hyp_1070
  push_cast at hlh
  have h_log_hyp_176 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul infPlaceFinPlaceDiscrDef.ne' val_fld_2864.ne'
  have h_step_hyp_2940 : 0 ≤ Real.log h := Real.log_nonneg h_step_hyp_26740
  have h_log_hyp_522 : Real.log (h * sc.T) ≤ Θ := hst.step.hT
  have h_le_hyp_9928 : (0 : ℝ) ≤ cs := Nat.cast_nonneg cs
  have h_log_le_hyp_638 : Real.log h + Real.log sc.T ≤ Θ := h_log_hyp_176 ▸ h_log_hyp_522
  have h_lt_hyp_1494 : 1000 * Real.log sc.T ≤ Θ := by linarith [mul_nonneg h_le_hyp_9928 h_le_hyp_4022]
  have prop_fld_1452 : ((cs : ℝ) + 1000) * Real.log sc.T ≤ sc.n := by
    have hc := hst.log_le_fld_56
    have h1 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [h_log_hyp_176]; linarith
    have h2 : 0 ≤ Real.log (h * sc.T) := by linarith
    push_cast at hc
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cs + 1000),
      mul_nonneg (by positivity : (0 : ℝ) ≤ cf + matrix_linear_eq_lem_2250) h2]
  have h_le_hyp_8254 : ((10 : ℕ) : ℝ) * Real.log sc.T ≤ sc.n := by push_cast; linarith [mul_nonneg h_le_hyp_9928 h_le_hyp_4022]
  have h_log_le_hyp_362 : (cs : ℝ) * Real.log sc.T ≤ sc.n := by linarith
  have h_le_hyp_7448 : Θ ^ (cs + 1000) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_step_hyp_2734.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have htT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have matrix_linear_exists_lem_1318 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_6104 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans h_le_hyp_7448
  have h_le_hyp_14338 : Θ ^ 4 ≤ sc.T := ((pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans h_le_hyp_7448).trans htT
  have h_le_hyp_11376 : Θ ^ 3 ≤ sc.T := h_le_hyp_6104.trans htT
  have h_le_hyp_2356 : 100 * Θ ≤ Θ ^ 2 := by linarith [mul_le_mul_of_nonneg_right h_le_hyp_4388 h_le_hyp_6660.le]
  have h_le_hyp_2042 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by linarith [mul_le_mul_of_nonneg_right h_le_hyp_4388 (sq_nonneg Θ)]
  have prop_fld_1586 : Θ ≤ sc.T := by linarith
  have h_lt_hyp_1032 : 0 < η := hst.step.coeff_eq_lem_930
  have h_le_hyp_4440 : Θ⁻¹ ≤ η := (inv_le_comm₀ h_lt_hyp_1032 h_le_hyp_6660).mp hst.step.eta
  have h_step_hyp_4904 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := Real.rpow_nonneg val_fld_2864.le _
  have hE : 100 * ConvexMeasureNs1482.tendstoDef sc 9 ≤ η := by
    have : 100 ≤ Θ ^ (cs + 1000) := h_le_hyp_4388.trans (le_self_pow₀ h_le_hyp_10286 (by omega))
    linarith [mul_le_mul_of_nonneg_right this h_step_hyp_4904]
  have h_lt_hyp_388 : (0 : ℝ) ≤ (sc.T)⁻¹ := by positivity
  have hTi : 10000 * (sc.T)⁻¹ ≤ η := by
    have : 10000 * (sc.T)⁻¹ ≤ Θ⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ val_fld_2864, inv_mul_eq_div, le_div_iff₀ h_le_hyp_6660]
      linarith
    linarith
  have hN1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_step_hyp_6686 : 2 * (Fintype.card σ : ℝ) ≤ Θ := by exact_mod_cast hst.step.names
  have h_log_le_hyp_774 : (e : ℝ) * Real.log 2 ≤ Θ := he.trans hst.prop_fld_430
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_eq_hyp_10 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_le_hyp_4608 : (0 : ℝ) ≤ (e : ℝ) * Real.log 2 := by positivity
  have h_le_hyp_15186 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.step.coreArithmeticDef_1150
  have h_lt_hyp_768 : (θ : ℝ) ≤ 1 := by exact_mod_cast h_step_hyp_16452
  have he'' : sc.e ≤ (sc.T ^ cs)⁻¹ :=
    matrix_linear_eq_zero_lem_1192.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  have h_eq_hyp_8740 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  obtain ⟨h_eq_hyp_260, -⟩ := hcu hx h_eq_hyp_7104 hk₀ hX hm h_eq_hyp_8740
  have h_step_hyp_35508 : 2 * (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (e : ℝ) * Real.log 2 + 1 ≤ 2 * Θ := by linarith
    linarith [mul_le_mul h_step_hyp_6686 h1 (by positivity) h_le_hyp_6660.le]
  have h_step_hyp_46870 : 3 * sc.n * Real.log sc.Y + 30 * Real.log sc.T ≤ U := by linarith
  have h_step_hyp_7164 : ∀ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ (e : ℝ) * Real.log 2 + 1 := fun _ => by
    rw [ConvexMeasureNs526.log_exists_lem_20]; linarith
  have h_log_le_hyp_1062 : (1 : ℝ) ≤ (e : ℝ) * Real.log 2 + 1 := by linarith
  have h_step_hyp_784 : ∀ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U := fun _ => by
    rw [ConvexMeasureNs526.log_exists_lem_20]; linarith
  have h_step_hyp_57974 : ∀ _α : σ, (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ Real.log ((2 ^ e₃ : ℕ) : ℝ) :=
    fun _ => by rw [ConvexMeasureNs526.log_exists_lem_20]; exact deriv_card_coeff_prop_lem
  have h_step_hyp_29384 : ∀ _α : σ, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ =>
    ConvexMeasureNs526.combinatorics_graph_le_lem_3098 val_fld_2864 hex h_le_hyp_8254
  have h_step_hyp_6254 : ∀ _α : σ, ((2 ^ e₂ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ =>
    ConvexMeasureNs526.combinatorics_graph_le_lem_3098 val_fld_2864 he₂ h_le_hyp_8254
  have h_eq_hyp_8344 : ∀ _α : σ, ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ ex : ℕ) : ℝ) := fun _ =>
    ConvexMeasureNs526.combinatorics_graph_le_lem_3098 val_fld_2864 (by omega) h_le_hyp_8254
  have h_step_hyp_54454 : ∀ _α : σ, ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e₂ : ℕ) : ℝ) := fun _ =>
    ConvexMeasureNs526.combinatorics_graph_le_lem_3098 val_fld_2864 (by omega) h_le_hyp_8254
  have h_step_hyp_19898 : ∀ _α : σ, ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ cs ≤ ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) := fun _ =>
    ConvexMeasureNs526.combinatorics_graph_le_lem_3098 val_fld_2864 le_rfl h_log_le_hyp_362
  have hc0 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr val_fld_2864
  have h_step_hyp_56090 : ∀ _α : σ, ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := fun _ => by
    push_cast
    gcongr
    exact Nat.le_ceil _
  have h_step_hyp_27384 : ∀ _α : σ, Real.log ((2 ^ e * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun _ => by
    have hc1 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
      have := Nat.ceil_lt_add_one val_fld_2864.le
      linarith
    have hlc : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
      rw [← Real.log_mul (by norm_num) val_fld_2864.ne']
      exact Real.log_le_log hc0 hc1
    push_cast
    rw [Real.log_mul (by positivity) (pow_pos hc0 10).ne', Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h_step_hyp_21902 : ∀ _α : σ, 3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ e : ℕ) : ℝ) := fun _ => by
    rw [ConvexMeasureNs526.log_exists_lem_20]; exact hlo
  have h_log_le_hyp_996 : (ex : ℝ) ≤ e := by exact_mod_cast (show ex ≤ e by omega)
  have h_log_le_hyp_840 : (ex : ℝ) * Real.log 2 ≤ (e : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right h_log_le_hyp_996 polynomial_rings_mem_of_mvpoly_poly_lem_170.le
  have val_fld_4070 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hNe : 2 * (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ Θ * Θ := mul_le_mul h_step_hyp_6686 h_log_le_hyp_774 h_le_hyp_4608 h_le_hyp_6660.le
  have h_eq_hyp_3912 : ∑ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [ConvexMeasureNs526.log_exists_lem_20, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_nonneg val_fld_4070 h_le_hyp_4608]
  have f32 : ∑ _α : σ, Real.log ((2 ^ ex : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [ConvexMeasureNs526.log_exists_lem_20, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_nonneg val_fld_4070 h_le_hyp_4608, mul_le_mul_of_nonneg_left h_log_le_hyp_840 val_fld_4070]
  have h_log_hyp_320 : Real.log ((∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) * ∏ _α : σ, ((2 ^ ex : ℕ) : ℝ)) ≤ Θ ^ 2 := by
    simp only [Finset.prod_const, Finset.card_univ]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, ConvexMeasureNs526.log_exists_lem_20,
      ConvexMeasureNs526.log_exists_lem_20]
    linarith [mul_le_mul_of_nonneg_left h_log_le_hyp_840 val_fld_4070]
  have hrange : R + 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹)) + 20 ≤ Θ ^ 3 := by
    have hlg : Real.log (Θ / (sc.T)⁻¹) = Real.log Θ + Real.log sc.T := by
      rw [div_inv_eq_mul, Real.log_mul h_le_hyp_6660.ne' val_fld_2864.ne']
    have h_log_le_hyp_806 : Real.log Θ ≤ Real.log sc.T := Real.log_le_log h_le_hyp_6660 prop_fld_1586
    have h_log_le_hyp_556 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_hyp_10286
    have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := θ.2
    have hA : ((θ : ℝ) + 2) * (1 + Real.log (Θ / (sc.T)⁻¹)) ≤ 3 * (1 + Θ / 500) := by
      rw [hlg]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have hB : 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹)) ≤ 200 * Θ * (3 * (1 + Θ / 500)) := by
      calc 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹))
          = 200 * Θ * (((θ : ℝ) + 2) * (1 + Real.log (Θ / (sc.T)⁻¹))) := by ring
        _ ≤ 200 * Θ * (3 * (1 + Θ / 500)) := mul_le_mul_of_nonneg_left hA (by positivity)
    linarith
  have h_le_hyp_7618 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have val_fld_1694 : (10 : ℝ) ^ 6 ≤ sc.T := by linarith
    have h_exp_le_hyp_2 : 10 ^ 4 * Θ ≤ sc.T := by linarith
    have val_fld_6406 : 10 ^ 9 * Θ ≤ sc.T ^ 2 := by linarith [mul_le_mul val_fld_1694 h_exp_le_hyp_2 (by positivity) val_fld_2864.le]
    linarith [mul_le_mul_of_nonneg_left val_fld_6406 infPlaceFinPlaceDiscrDef.le]
  have hp2 : ∀ k : ℕ, NeZero (2 ^ k) := fun k => ⟨by positivity⟩
  have h_ne_zero_hyp_604 : NeZero (2 ^ e * ⌈sc.T⌉₊ ^ 10) :=
    ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by positivity) (pow_pos (Nat.ceil_pos.mpr val_fld_2864) _))⟩
  obtain ⟨st, hy, h_step_hyp_54034, h_step_hyp_19300⟩ := hsa (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀)
    (lo := 3 * sc.n * Real.log sc.Y) (U := U) (zc := (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n)
    (z := (e : ℝ) * Real.log 2 + 1) (σ := σ) (K := K) (P' := P') (P := P)
    (q := fun _ => 2 ^ e) (qx := fun _ => 2 ^ ex) (q₁ := fun _ => 2 ^ e₂) (q₁' := fun _ => 2 ^ (e₃ + 2 * sc.n))
    (q₃ := fun _ => 2 ^ e₃) (Q := fun _ => 2 ^ e * ⌈sc.T⌉₊ ^ 10) (R := R) (D := D) (o := o) (ε := ε) (δ := δ)
    (δ₁ := δ₁) (S := sc.T ^ (1 / 1000 : ℝ)) (Λ := 2) (e₀ := (sc.T)⁻¹) (MatrixLinearNs1250 := h * sc.T ^ 2) (S₁ := sc.T)
    (h_step_hyp_30626 := (sc.T)⁻¹) (s := Θ) θ u h_step_hyp_56632 he'' h_eq_hyp_260 hK hP' hP h_le_hyp_10488 h_step_hyp_16452 hKP h_step_hyp_32178 h_step_hyp_35508 h_eq_hyp_8740 h_step_hyp_46870 h_step_hyp_7164 h_log_le_hyp_1062 h_step_hyp_784 h_step_hyp_57974
    h_step_hyp_29384 h_step_hyp_6254 h_eq_hyp_8344 h_step_hyp_54454 h_step_hyp_19898 h_step_hyp_56090 h_step_hyp_27384 h_step_hyp_47996 h_step_hyp_21902 log_height_finrank_le_lem_62 h_step_hyp_46372 mvpoly_poly_ideal_exists_lem_42 absDef_164 h_eq_hyp_3912 f32 h_eq_hyp_1778 h_le_hyp_10286 prop_fld_1586 h_log_hyp_320 (hR.trans prop_fld_1586)
    (hrange.trans h_le_hyp_11376) h_le_hyp_7618
  have h_eq_hyp_6942 : D + 20 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    have hl : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
      rw [Real.log_mul infPlaceFinPlaceDiscrDef.ne' (by positivity), Real.log_pow]
      push_cast
      linarith
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_step_hyp_26740 (one_le_pow₀ val_fld_5822))
    have h_dvd_hyp_98 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans h_eq_hyp_1070
    have h7 : 40 * sc.T ^ 7 ≤ sc.T ^ 8 := by
      have := mul_le_mul_of_nonneg_right (show (40 : ℝ) ≤ sc.T by linarith) (pow_pos val_fld_2864 7).le
      linarith [this]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 20 * sc.T ^ 6),
      mul_le_mul_of_nonneg_left prop_fld_1586 (by positivity : (0 : ℝ) ≤ 40 * sc.T ^ 6)]
  have h_supp_eq_hyp_58 : o + (20 + 4 * (θ : ℝ)) * (sc.T)⁻¹ ≤ o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have h1 : sc.T ^ (-(9 / 10 : ℝ)) = sc.T ^ (1 / 10 : ℝ) * (sc.T)⁻¹ := by
      rw [show (-(9 / 10 : ℝ)) = 1 / 10 + (-1) by norm_num, Real.rpow_add val_fld_2864, Real.rpow_neg_one]
    have h2 : Θ ≤ sc.T ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 1000 : ℝ) ≤ 1 / 10 by norm_num)
      linarith
    rw [h1]
    linarith [mul_le_mul_of_nonneg_right h2 h_lt_hyp_388,
      mul_le_mul_of_nonneg_right (show 20 + 4 * (θ : ℝ) ≤ Θ by linarith) h_lt_hyp_388]
  have h_le_hyp_10680 : ε + ConvexMeasureNs1482.convexMeasureDef_656 sc ≤ ε + η := by
    have := ConvexMeasureNs526.convex_measure_exists_lem_280 (sc := sc) (k := 3) (by norm_num)
    unfold ConvexMeasureNs1482.convexMeasureDef_656
    linarith
  obtain ⟨st', hy'⟩ := AbelianHeightsNs16.mono h_eq_hyp_6942 hrange h_supp_eq_hyp_58 h_le_hyp_10680 st
  have hr0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hr1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  refine ⟨⟨st', ?_, ?_, ?_⟩⟩
  · rw [hy', hy]
    exact PolynomialRingsNs52.convex_measure_prop_lem_1650 _ (PolynomialRingsNs52.convex_measure_prop_lem_278 (ConvexMeasureNs1482.convex_measure_prop_of_log_sum_lem h_step_hyp_16452 absDef_164 h_eq_hyp_3912 f32) (by norm_num) le_rfl)
  · intro PolynomialRingsNs2192 _ h_coeff_mem_hyp_6 h_log_le_hyp_894 J
    rw [hy']
    refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (h_step_hyp_54034 PolynomialRingsNs2192 h_coeff_mem_hyp_6 (fun i => ⟨(h_log_le_hyp_894 i).1, (h_log_le_hyp_894 i).2.trans (by linarith)⟩) J) ?_
    rw [Fintype.card_sum]
    push_cast
    have hs : Real.sqrt ((Fintype.card σ : ℝ) + Fintype.card σ) ≤ 3 / 2 * Real.sqrt (Fintype.card σ) := by
      rw [show (3 / 2 : ℝ) * Real.sqrt (Fintype.card σ) = Real.sqrt ((3 / 2) ^ 2 * Fintype.card σ) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h4 := ConvexMeasureNs526.convex_measure_exists_lem_280 (sc := sc) (k := 4) (by norm_num)
    have h_eq_hyp_5498 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 4 := Real.rpow_nonneg val_fld_2864.le _
    calc (δ + ConvexMeasureNs1482.tendstoDef sc 4) * Real.sqrt ((Fintype.card σ : ℝ) + Fintype.card σ)
        ≤ (δ + ConvexMeasureNs1482.tendstoDef sc 4) * (3 / 2 * Real.sqrt (Fintype.card σ)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ (2 * δ + η) * Real.sqrt (Fintype.card σ) := by
          linarith [mul_le_mul_of_nonneg_right
            (show 3 / 2 * δ + 3 / 2 * ConvexMeasureNs1482.tendstoDef sc 4 ≤ 2 * δ + η by linarith) hr0]
  · intro h_step_hyp_47706 hζ
    rw [hy']
    refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (h_step_hyp_19300 h_step_hyp_47706 hζ) ?_
    have h_card_le_hyp_214 : (Fintype.card σ : ℝ) ≤ Θ ^ 4 := by
      linarith [mul_le_mul_of_nonneg_right h_le_hyp_10286 (by positivity : (0 : ℝ) ≤ Θ ^ 3)]
    have val_fld_1524 : (0 : ℝ) < sc.T ^ 4 := by positivity
    have schemes_curves_mem_lem_272 : artinGaloisDef_72 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * (sc.T)⁻¹ := by
      refine ConvexMeasureNs526.convex_measure_le_lem_4322 h_le_hyp_10286 h_le_hyp_14338 matrix_linear_exists_lem_1318 htT (by positivity) ?_
      calc (sc.T ^ 9)⁻¹ ≤ (sc.T ^ 4)⁻¹ := inv_anti₀ val_fld_1524 (pow_le_pow_right₀ val_fld_5822 (by norm_num))
        _ ≤ Θ ^ 4 * (sc.T ^ 4)⁻¹ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h_le_hyp_10286)
    have core_arithmetic_eq_lem_1694 : artinGaloisDef_72 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * (sc.T)⁻¹ :=
      ConvexMeasureNs526.convex_measure_le_lem_4322 h_le_hyp_10286 h_le_hyp_14338 matrix_linear_exists_lem_1318 htT (by positivity)
        (mul_le_mul_of_nonneg_right h_card_le_hyp_214 (by positivity))
    have h3 := ConvexMeasureNs526.convex_measure_exists_lem_280 (sc := sc) (k := 3) (by norm_num)
    have h2 := ConvexMeasureNs526.convex_measure_exists_lem_280 (sc := sc) (k := 2) (by norm_num)
    have h_le_hyp_10858 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := Real.rpow_nonneg val_fld_2864.le _
    linarith [mul_le_mul_of_nonneg_right h3 hr0, mul_le_mul_of_nonneg_right h2 hr0,
      mul_le_mul_of_nonneg_left hr1 h_step_hyp_4904, mul_le_mul_of_nonneg_left hr1 h_lt_hyp_388,
      mul_le_mul_of_nonneg_right (show 55 * (sc.T)⁻¹ + 8 * ConvexMeasureNs1482.tendstoDef sc 9 ≤ η by linarith) hr0]

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
