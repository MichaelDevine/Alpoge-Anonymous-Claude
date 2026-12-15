module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesIntegral42
public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureMeasurable
public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLog
public import Proofs.ConvexMeasure.ConvexMeasureNs374MeasurableAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs374MeasurableEqZero
public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLogPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs374IntegrableMeasurableAbs

@[expose] public section

namespace ArtinDedekindLSeries

open Complex MeasureTheory ConvexMeasureNs374

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

set_option maxHeartbeats 800000 in
theorem integral_le_of_norm_sum_lem (hq : IsConvexMeasureExistsPred46 sh) (h_coeff_eq_hyp_48 : AnalyticZeroFree.ConvexMeasureNs2038 sh) (γ : ℝ) (ψ : G → ℂ)
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (m : ℕ) (β : ℝ), 4 ≤ m → 0 < β → β ≤ 1 / (4 * m) →
      ∃ (K0 : ℕ) (A C1 : ℝ), ∀ ε δ MatrixLinearNs2180 : ℝ, 0 < ε → ε < 1 / 8 → 0 < δ →
        ∃ T ≥ MatrixLinearNs2180, ∃ F PolynomialRingsNs244 BinaryPolynomial : G → ℝ → ℝ,
          IsSuppSubsetPred4 T F ∧ (∀ τ u, 0 ≤ F τ u) ∧
          ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 ≤ C0 * (2 * ε * T) ∧
          (∀ τ u, F τ u = target γ ψ (2 * ε * T) T τ u + PolynomialRingsNs244 τ u + BinaryPolynomial τ u) ∧
          (∀ τ, IntervalIntegrable (PolynomialRingsNs244 τ) volume 0 T ∧ IntervalIntegrable (BinaryPolynomial τ) volume 0 T) ∧
          (∀ τ t, ‖integralDef_42 T (PolynomialRingsNs244 τ) t‖ ≤ C0 * m * logDef_12 (2 * ε * T) T * β ∧
            (t ≠ 0 → ‖integralDef_42 T (PolynomialRingsNs244 τ) t‖ ≤ C0 * m * logDef_12 (2 * ε * T) T / |t|)) ∧
          (∀ τ t, ‖integralDef_42 T (BinaryPolynomial τ) t‖ ≤ C0 * (1 + |γ|) * logDef_12 (2 * ε * T) T / m ∧
            (t ≠ 0 → ‖integralDef_42 T (BinaryPolynomial τ) t‖ ≤ C0 * (1 + |γ|) * logDef_12 (2 * ε * T) T / |t|)) ∧
          IsLogPrimeSumLtPred2 sh K0 T (expDef_22 F) ≤
            sumIntegralDef_10 T (expDef_22 F) * mass_2 T (expDef_22 F) / Fintype.card G +
              A * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) +
                  δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  classical
  refine ⟨1100 * ((Fintype.card G : ℝ) + 1), by positivity, ?_⟩
  intro m β hm h_ne_zero_hyp_1696 h_step_hyp_7330
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h_le_hyp_3382 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_hyp_12356 : β ≤ 1 / 16 := by
    refine h_step_hyp_7330.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨c1, hc1, C1, K0, h_step_hyp_18422⟩ := hq β h_ne_zero_hyp_1696 (by linarith)
  refine ⟨K0, 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1), C1, ?_⟩
  intro ε δ MatrixLinearNs2180 hε h_step_hyp_14102 hδ
  obtain ⟨T, h_step_hyp_26376, η, hη, h_le_hyp_5230, φ, h_step_hyp_20040, h_step_hyp_53272, h_measurable_hyp_72, hQ⟩ :=
    h_step_hyp_18422 ε hε (by linarith) δ hδ (max MatrixLinearNs2180 (1 / (2 * ε) + 4 * Real.log (1 / ε + 1) + 2))
  have h_le_hyp_11264 : MatrixLinearNs2180 ≤ T := le_trans (le_max_left _ _) h_step_hyp_26376
  have h_le_hyp_7550 : 1 / (2 * ε) + 4 * Real.log (1 / ε + 1) + 2 ≤ T := le_trans (le_max_right _ _) h_step_hyp_26376
  have h_log_le_hyp_998 : 0 ≤ Real.log (1 / ε + 1) := Real.log_nonneg (by
    have : 0 < 1 / ε := by positivity
    linarith)
  have h_le_hyp_9798 : 0 < 1 / (2 * ε) := by positivity
  have val_fld_6406 : 2 ≤ T := by linarith
  have val_fld_2864 : 0 < T := by linarith
  have hu0 : 1 ≤ 2 * ε * T := by
    have h1 : 1 / (2 * ε) ≤ T := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have h_log_hyp_348 : 4 * Real.log (1 / ε + 1) ≤ T := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 1 / (m : ℝ) := ⟨_, rfl⟩
  have h_le_hyp_10234 : 0 < Δ := by rw [hΔ]; positivity
  have h_abs_le_hyp_96 : Δ ≤ 1 / 4 := by rw [hΔ, div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have h_le_hyp_8892 : 4 * β ≤ Δ := by
    rw [hΔ]
    have h1 : β ≤ 1 / (4 * m) := h_step_hyp_7330
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ hm0]
    linarith
  have h_eq_hyp_5680 : (m : ℝ) = 1 / Δ := by rw [hΔ, one_div_one_div]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌊T / Δ⌋₊ - 1 := ⟨_, rfl⟩
  have h_eq_hyp_1302 : 1 ≤ ⌊T / Δ⌋₊ := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ h_le_hyp_10234]
    linarith
  have hRT : (R : ℝ) * Δ ≤ T := by
    have h1 : (R : ℝ) + 1 = ⌊T / Δ⌋₊ := by rw [hR]; push_cast [Nat.cast_sub h_eq_hyp_1302]; ring
    have h2 : (⌊T / Δ⌋₊ : ℝ) * Δ ≤ T := by
      have := Nat.floor_le (show 0 ≤ T / Δ by positivity)
      rwa [le_div_iff₀ h_le_hyp_10234] at this
    nlinarith
  have hTR : T ≤ ((R : ℝ) + 2) * Δ := by
    have h1 : (R : ℝ) + 1 = ⌊T / Δ⌋₊ := by rw [hR]; push_cast [Nat.cast_sub h_eq_hyp_1302]; ring
    have h2 := Nat.lt_floor_add_one (T / Δ)
    rw [div_lt_iff₀ h_le_hyp_10234] at h2
    nlinarith
  have hM1 : 1 ≤ logDef_12 (2 * ε * T) T := by
    unfold logDef_12
    have h5 : (5 : ℝ) ≤ 1 + T / (2 * ε * T) := by
      rw [show T / (2 * ε * T) = 1 / (2 * ε) by field_simp]
      rw [le_div_iff₀ (by positivity)] at *
      have : 4 ≤ 1 / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hl : 1 ≤ Real.log (1 + T / (2 * ε * T)) := by
      have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ Real.log 5 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have := Real.exp_one_lt_d9
        norm_num at this ⊢
        linarith
      exact core_arithmetic_eq_lem_23628.trans (Real.log_le_log (by norm_num) h5)
    nlinarith
  have h_step_hyp_22504 := fun τ : G => ConvexMeasureNs374.convex_measure_prop_of_measurable_norm_lem hψ (u0 := 2 * ε * T) (T := T) (Δ := Δ) (β := β)
    (R := R) τ hu0 h_le_hyp_10234 h_abs_le_hyp_96 h_ne_zero_hyp_1696 hRT hTR hM1
    (ConvexMeasureNs374.coreArithmeticDef_454 φ η β ε T Δ τ) (ConvexMeasureNs374.coreArithmeticDef_892 φ η β ε T Δ γ ψ τ)
    (fun r => ConvexMeasureNs374.sumDef_600 η β (ConvexMeasureNs374.coreArithmeticDef_2360 φ ε T Δ τ r))
    (fun r => div_nonneg
      (intervalIntegral.integral_nonneg (by nlinarith) fun u _ =>
        ((ConvexMeasureNs374.cont_subset_lem_2 hψ (γ := γ) (by linarith : (0 : ℝ) < 2 * ε * T) val_fld_2864.le τ).2.1 u).1)
      (intervalIntegral.integral_nonneg (by linarith) fun u _ =>
        ((ConvexMeasureNs374.measurable_eq_zero_lem_22 hη h_le_hyp_5230 h_le_hyp_8892 (by linarith) (by positivity : (0 : ℝ) ≤ (r : ℝ) * Δ)
          (fun k => (h_step_hyp_20040 _ _ _ _).1) (fun k hk => h_step_hyp_53272 _ _ _ _ hk)).2.1 u).1))
    (fun r => (ConvexMeasureNs374.measurable_eq_zero_lem_22 hη h_le_hyp_5230 h_le_hyp_8892 (by linarith) (by positivity)
          (fun k => (h_step_hyp_20040 _ _ _ _).1) (fun k hk => h_step_hyp_53272 _ _ _ _ hk)).1)
    (fun r => (ConvexMeasureNs374.measurable_eq_zero_lem_22 hη h_le_hyp_5230 h_le_hyp_8892 (by linarith) (by positivity)
          (fun k => (h_step_hyp_20040 _ _ _ _).1) (fun k hk => h_step_hyp_53272 _ _ _ _ hk)).2.1)
    (fun r => (ConvexMeasureNs374.measurable_eq_zero_lem_22 hη h_le_hyp_5230 h_le_hyp_8892 (by linarith) (by positivity)
          (fun k => (h_step_hyp_20040 _ _ _ _).1) (fun k hk => h_step_hyp_53272 _ _ _ _ hk)).2.2.1)
    (fun r => (ConvexMeasureNs374.measurable_eq_zero_lem_22 hη h_le_hyp_5230 h_le_hyp_8892 (by linarith) (by positivity)
          (fun k => (h_step_hyp_20040 _ _ _ _).1) (fun k hk => h_step_hyp_53272 _ _ _ _ hk)).2.2.2.2.1)
    (fun r => (ConvexMeasureNs374.measurable_eq_zero_lem_22 hη h_le_hyp_5230 h_le_hyp_8892 (by linarith) (by positivity)
          (fun k => (h_step_hyp_20040 _ _ _ _).1) (fun k hk => h_step_hyp_53272 _ _ _ _ hk)).2.2.2.2.2.1)
    (fun r => (ConvexMeasureNs374.measurable_eq_zero_lem_22 hη h_le_hyp_5230 h_le_hyp_8892 (by linarith) (by positivity)
          (fun k => (h_step_hyp_20040 _ _ _ _).1) (fun k hk => h_step_hyp_53272 _ _ _ _ hk)).2.2.2.2.2.2.1)
    (fun r hr => by
      have h_mem_hyp_1330 : (r : ℝ) * Δ ≤ T := by
        have : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
        nlinarith
      obtain ⟨-, -, -, -, -, h_lt_hyp_926, -, -⟩ := ConvexMeasureNs374.convex_measure_prop_of_log_exp_lem_2 (φ := φ) (c1 := c1) hη h_le_hyp_5230
        h_le_hyp_12356 hε h_step_hyp_14102 hc1 h_le_hyp_10234 hu0 h_log_hyp_348 h_step_hyp_20040 h_measurable_hyp_72 h_mem_hyp_1330 τ
      have h_sum_hyp_258 := (ConvexMeasureNs374.measurable_eq_zero_lem_22 hη h_le_hyp_5230 h_le_hyp_8892 (by linarith) (by positivity : (0 : ℝ) ≤ (r : ℝ) * Δ)
          (fun k => (h_step_hyp_20040 τ ⌊(r : ℝ) * Δ⌋₊ (ConvexMeasureNs374.expDef_54 ε T Δ r) k).1)
          (fun k hk => h_step_hyp_53272 τ ⌊(r : ℝ) * Δ⌋₊ (ConvexMeasureNs374.expDef_54 ε T Δ r) k hk)).2.2.2.2.2.1
      have hI : 0 < ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, ConvexMeasureNs374.coreArithmeticDef_454 φ η β ε T Δ τ r u :=
        lt_of_lt_of_le (by positivity) h_sum_hyp_258
      show (ConvexMeasureNs374.coreArithmeticDef_892 φ η β ε T Δ γ ψ τ r) * _ = _
      unfold ConvexMeasureNs374.coreArithmeticDef_892
      exact div_mul_cancel₀ _ hI.ne')
  have core_arithmetic_exists_lem_630 := fun τ : G => ConvexMeasureNs374.measurable_abs_le_of_norm_lem hψ (γ := γ) hu0 h_le_hyp_10234 (by linarith) hRT hTR τ
  have val_prod_le_lem_4 := fun τ : G => ConvexMeasureNs374.cont_subset_lem_2 hψ (γ := γ) (by linarith : (0 : ℝ) < 2 * ε * T) val_fld_2864.le τ
  refine ⟨T, h_le_hyp_11264, coreArithmeticDef_326 φ η β ε T Δ γ ψ R,
    fun τ u => coreArithmeticDef_326 φ η β ε T Δ γ ψ R τ u - ConvexMeasureNs374.IsSumIntegralLePred2 γ ψ (2 * ε * T) T Δ R τ u,
    fun τ u => ConvexMeasureNs374.IsSumIntegralLePred2 γ ψ (2 * ε * T) T Δ R τ u - target γ ψ (2 * ε * T) T τ u,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    obtain ⟨h1, h2, h3, -⟩ := h_step_hyp_22504 τ
    exact ⟨h1, h2, h3⟩
  · intro τ u
    exact ((h_step_hyp_22504 τ).2.2.2.1 u).1
  · calc ∑ τ : G, ∫ u in (0 : ℝ)..T, coreArithmeticDef_326 φ η β ε T Δ γ ψ R τ u ^ 2 ≤ ∑ τ : G, 512 * (2 * ε * T) :=
          Finset.sum_le_sum fun τ _ => (h_step_hyp_22504 τ).2.2.2.2.1
      _ = (Fintype.card G : ℝ) * (512 * (2 * ε * T)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1100 * ((Fintype.card G : ℝ) + 1) * (2 * ε * T) := by nlinarith
  · intro τ u
    ring
  · intro τ
    have h_le_hyp_11452 : ∀ u, 0 ≤ coreArithmeticDef_326 φ η β ε T Δ γ ψ R τ u ∧ coreArithmeticDef_326 φ η β ε T Δ γ ψ R τ u ≤ 16 :=
      fun u => (h_step_hyp_22504 τ).2.2.2.1 u
    have h_eq_hyp_1120 := (h_step_hyp_22504 τ).1
    obtain ⟨h_step_hyp_1450, hPb, -, -, -⟩ := core_arithmetic_exists_lem_630 τ
    have htm := (val_prod_le_lem_4 τ).1
    have h_measurable_hyp_94 : Measurable (fun u => coreArithmeticDef_326 φ η β ε T Δ γ ψ R τ u - ConvexMeasureNs374.IsSumIntegralLePred2 γ ψ (2 * ε * T) T Δ R τ u) := by
      have : (fun u => coreArithmeticDef_326 φ η β ε T Δ γ ψ R τ u - ConvexMeasureNs374.IsSumIntegralLePred2 γ ψ (2 * ε * T) T Δ R τ u) =
          fun u => coreArithmeticDef_326 φ η β ε T Δ γ ψ R τ u - target γ ψ (2 * ε * T) T τ u -
            (ConvexMeasureNs374.IsSumIntegralLePred2 γ ψ (2 * ε * T) T Δ R τ u - target γ ψ (2 * ε * T) T τ u) := by
        funext u; ring
      rw [this]
      exact (h_eq_hyp_1120.sub htm).sub h_step_hyp_1450
    constructor
    · refine ConvexMeasureNs374.integrable_prop_of_measurable_abs_lem_18 h_measurable_hyp_94 (K := 22) (fun u => ?_) 0 T
      obtain ⟨h_step_hyp_62540, h1b⟩ := h_le_hyp_11452 u
      obtain ⟨h_step_hyp_34306, h2b⟩ := abs_le.1 (hPb u)
      obtain ⟨h3a, h_step_hyp_14808⟩ := (val_prod_le_lem_4 τ).2.1 u
      have h4 : 2 * ε * T / (2 * ε * T + max u 0) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_right u 0]
      rw [abs_le]
      constructor <;> linarith
    · exact ConvexMeasureNs374.integrable_prop_of_measurable_abs_lem_18 h_step_hyp_1450 hPb 0 T
  · intro τ t
    obtain ⟨-, -, -, -, -, h_step_hyp_24730, h_abs_sum_mem_hyp_2⟩ := h_step_hyp_22504 τ
    have prop_fld_1538 : 0 ≤ logDef_12 (2 * ε * T) T := by linarith
    have hC : (128 : ℝ) ≤ 1100 * ((Fintype.card G : ℝ) + 1) := by
      have : (0 : ℝ) ≤ Fintype.card G := by positivity
      nlinarith
    have hmM : 0 ≤ (m : ℝ) * logDef_12 (2 * ε * T) T := by positivity
    constructor
    · refine (h_step_hyp_24730 t).trans ?_
      rw [← h_eq_hyp_5680]
      have := mul_le_mul_of_nonneg_right hC (mul_nonneg hmM h_ne_zero_hyp_1696.le)
      nlinarith
    · intro ht
      refine (h_abs_sum_mem_hyp_2 t ht).trans ?_
      rw [← h_eq_hyp_5680]
      have hC' : (208 : ℝ) ≤ 1100 * ((Fintype.card G : ℝ) + 1) := by
        have : (0 : ℝ) ≤ Fintype.card G := by positivity
        nlinarith
      have := mul_le_mul_of_nonneg_right hC' hmM
      rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
      nlinarith
  · intro τ t
    obtain ⟨h_step_hyp_1450, hPb, hPi, h_step_hyp_37292, h_step_hyp_25710⟩ := core_arithmetic_exists_lem_630 τ
    have hγ : 0 ≤ |γ| := abs_nonneg γ
    have hM := hM1
    have hcard : (0 : ℝ) ≤ Fintype.card G := by positivity
    constructor
    · refine (ConvexMeasureNs374.norm_abs_le_of_integrable_lem_2 val_fld_2864.le
        (ConvexMeasureNs374.integrable_prop_of_measurable_abs_lem_18 h_step_hyp_1450 hPb 0 T) t).trans ?_
      refine hPi.trans ?_
      rw [show 1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * logDef_12 (2 * ε * T) T / (m : ℝ) =
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * (Δ * logDef_12 (2 * ε * T) T) by
        rw [hΔ]; ring]
      have h1 : 8 * (1 + |γ|) * Δ * (1 + logDef_12 (2 * ε * T) T) ≤
          16 * (1 + |γ|) * (Δ * logDef_12 (2 * ε * T) T) := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 8 * (1 + |γ|) * Δ by positivity)
        nlinarith
      have h2 : 16 * (1 + |γ|) * (Δ * logDef_12 (2 * ε * T) T) ≤
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * (Δ * logDef_12 (2 * ε * T) T) := by
        have : 0 ≤ (1 + |γ|) * (Δ * logDef_12 (2 * ε * T) T) := by positivity
        nlinarith
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ = _ := by ring
    · intro ht
      refine (ConvexMeasureNs374.norm_abs_le_of_measurable_lem_2 val_fld_2864.le h_step_hyp_1450 h_step_hyp_37292 (fun u _ => hPb u) ht).trans ?_
      rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
      have h1 : 2 * (2 * 4 + (eVariationOn (fun u => ConvexMeasureNs374.IsSumIntegralLePred2 γ ψ (2 * ε * T) T Δ R τ u -
          target γ ψ (2 * ε * T) T τ u) (Set.Icc 0 T)).toReal) ≤
          96 * (1 + |γ|) * logDef_12 (2 * ε * T) T := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 20 * (1 + |γ|) by positivity)
        nlinarith
      have h2 : 96 * (1 + |γ|) * logDef_12 (2 * ε * T) T ≤
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * logDef_12 (2 * ε * T) T := by
        have : 0 ≤ (1 + |γ|) * logDef_12 (2 * ε * T) T := by positivity
        nlinarith
      exact h1.trans h2
  · exact ConvexMeasureNs374.convex_measure_prop_of_log_norm_lem_4 (m := m) hm hΔ hη h_le_hyp_5230 h_step_hyp_7330 hRT hψ hε h_step_hyp_14102 hc1 hδ hu0 h_log_hyp_348 h_step_hyp_20040 h_step_hyp_53272 h_measurable_hyp_72 hQ
      (fun τ u => (h_step_hyp_22504 τ).2.2.2.1 u)

end ArtinDedekindLSeries
