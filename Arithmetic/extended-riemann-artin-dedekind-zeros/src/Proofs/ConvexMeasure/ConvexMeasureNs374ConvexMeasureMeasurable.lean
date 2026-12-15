module

public import Proofs.ConvexMeasure.ConvexMeasureNs374MeasurableAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs374IntegrableMeasurableAbs
public import Proofs.CoreArithmetic.ConvexMeasureNs374SumLe272
public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs374IntegralEq294

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem convex_measure_prop_of_measurable_norm_lem {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ β : ℝ} {R : ℕ} (τ : G)
    (hu0 : 1 ≤ u0) (h_le_hyp_10234 : 0 < Δ) (h_abs_le_hyp_96 : Δ ≤ 1 / 4) (hβ : 0 < β) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (hM1 : 1 ≤ logDef_12 u0 T)
    (h : ℕ → ℝ → ℝ) (c core_arithmetic_eq_of_matrix_lem_476 : ℕ → ℝ) (hc0 : ∀ r : ℕ, 0 ≤ c r)
    (h_step_hyp_53824 : ∀ r : ℕ, Measurable (h r)) (infPlaceFinPlaceDiscrDef : ∀ r u, 0 ≤ h r u ∧ h r u ≤ core_arithmetic_eq_of_matrix_lem_476 r)
    (h_step_hyp_8682 : ∀ (r : ℕ) (u : ℝ), u ∉ Set.Ico ((r : ℝ) * Δ) ((r : ℝ) * Δ + Δ) → h r u = 0)
    (h_step_hyp_33808 : ∀ r : ℕ, eVariationOn (h r) Set.univ ≤ ENNReal.ofReal (4 * core_arithmetic_eq_of_matrix_lem_476 r))
    (h_step_hyp_16798 : ∀ r : ℕ, core_arithmetic_eq_of_matrix_lem_476 r * Δ / 8 ≤ ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r u)
    (h_step_hyp_492 : ∀ r : ℕ, ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ,
      |h r u - (∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v) / Δ| ≤
        64 * β / Δ * ∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v)
    (hc : ∀ r : ℕ, r < R → c r * (∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r u) =
      ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) :
    Measurable (fun u => ∑ r ∈ Finset.range R, c r * h r u) ∧ BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) ∧
      (∀ u, u ∉ Set.Icc 0 T → ∑ r ∈ Finset.range R, c r * h r u = 0) ∧
      (∀ u, 0 ≤ ∑ r ∈ Finset.range R, c r * h r u ∧ ∑ r ∈ Finset.range R, c r * h r u ≤ 16) ∧
      ∫ u in (0 : ℝ)..T, (∑ r ∈ Finset.range R, c r * h r u) ^ 2 ≤ 512 * u0 ∧
      (∀ t, ‖integralDef_42 T (fun u => ∑ r ∈ Finset.range R, c r * h r u - IsSumIntegralLePred2 γ ψ u0 T Δ R τ u) t‖ ≤ 128 * (1 / Δ) * logDef_12 u0 T * β) ∧
      (∀ t, t ≠ 0 → ‖integralDef_42 T (fun u => ∑ r ∈ Finset.range R, c r * h r u - IsSumIntegralLePred2 γ ψ u0 T Δ R τ u) t‖ ≤ 208 * (1 / Δ) * logDef_12 u0 T / |t|) := by
  have h_step_hyp_32494 : Δ ≤ 1 := by linarith
  have h_lt_hyp_1450 : 0 < u0 := by linarith
  have val_fld_2864 : 0 ≤ T := le_trans (by positivity) hRT
  obtain ⟨htm, val_prod_le_lem_4, hto, h_le_hyp_4090⟩ := cont_subset_lem_2 hψ (γ := γ) h_lt_hyp_1450 val_fld_2864 τ
  have h_step_hyp_46800 : ∀ r : ℕ, (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := fun r => by nlinarith
  have h_step_hyp_20996 : ∀ r : ℕ, ((r : ℝ) + 1) * Δ = (r : ℝ) * Δ + Δ := fun r => by ring
  have h_abs_le_hyp_200 : ∀ u, |target γ ψ u0 T τ u| ≤ 2 := fun u => by
    rw [abs_of_nonneg (val_prod_le_lem_4 u).1]
    have h1 := (val_prod_le_lem_4 u).2
    have h2 : u0 / (u0 + max u 0) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [le_max_right u 0]
    linarith
  have h_mem_hyp_1378 : ∀ a b, IntervalIntegrable (target γ ψ u0 T τ) volume a b :=
    integrable_prop_of_measurable_abs_lem_18 htm h_abs_le_hyp_200
  have h_log_height_le_hyp_12 : ∀ r : ℕ, 0 ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u :=
    fun r => intervalIntegral.integral_nonneg (h_step_hyp_46800 r) (fun u _ => (val_prod_le_lem_4 u).1)
  have h_le_hyp_9018 : ∀ r : ℕ, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) ≤
      2 * (u0 / (u0 + r * Δ)) * Δ := by
    intro r
    calc _ ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, 2 * (u0 / (u0 + r * Δ)) := by
          refine intervalIntegral.integral_mono_on (h_step_hyp_46800 r) (h_mem_hyp_1378 _ _) intervalIntegrable_const ?_
          intro u hu
          refine (val_prod_le_lem_4 u).2.trans ?_
          have h0 : (0 : ℝ) ≤ r * Δ := by positivity
          have h1 : (r : ℝ) * Δ ≤ max u 0 := le_trans hu.1 (le_max_left _ _)
          have h2 : u0 / (u0 + max u 0) ≤ u0 / (u0 + r * Δ) :=
            div_le_div_of_nonneg_left h_lt_hyp_1450.le (by positivity) (by linarith)
          linarith
      _ = 2 * (u0 / (u0 + r * Δ)) * Δ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have h_lt_hyp_2210 : ∀ r : ℕ, u0 / (u0 + r * Δ) ≤ 1 := fun r => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ r * Δ := by positivity
    linarith
  have h_lt_hyp_1542 : ∀ r : ℕ, 0 ≤ u0 / (u0 + r * Δ) := fun r => by positivity
  have h_step_hyp_19612 : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) ≤
      2 * logDef_12 u0 T := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := target γ ψ u0 T τ)
      (μ := volume) (a := fun k : ℕ => (k : ℝ) * Δ) (n := R) (fun k _ => h_mem_hyp_1378 _ _)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at hsum
    rw [hsum]
    refine le_trans ?_ h_le_hyp_4090
    exact intervalIntegral.integral_mono_interval le_rfl (by positivity) hRT
      (Filter.Eventually.of_forall fun u => (val_prod_le_lem_4 u).1) (h_mem_hyp_1378 _ _)
  have polynomial_rings_eq_lem_148 : ∀ r : ℕ, r < R → c r * core_arithmetic_eq_of_matrix_lem_476 r ≤ 16 * (u0 / (u0 + r * Δ)) := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (h_step_hyp_16798 r) (hc0 r)
    rw [hc r hr] at h1
    have h2 := h_le_hyp_9018 r
    have h3 : c r * core_arithmetic_eq_of_matrix_lem_476 r * Δ ≤ 16 * (u0 / (u0 + r * Δ)) * Δ := by nlinarith
    exact le_of_mul_le_mul_right h3 h_le_hyp_10234
  have h_step_hyp_48136 : ∀ r : ℕ, r < R → c r * core_arithmetic_eq_of_matrix_lem_476 r * Δ ≤
      8 * ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (h_step_hyp_16798 r) (hc0 r)
    rw [hc r hr] at h1
    nlinarith
  have hch : ∀ r : ℕ, r < R → ∀ u, 0 ≤ c r * h r u ∧ c r * h r u ≤ 16 * (u0 / (u0 + r * Δ)) :=
    fun r hr u => ⟨mul_nonneg (hc0 r) (infPlaceFinPlaceDiscrDef r u).1,
      (mul_le_mul_of_nonneg_left (infPlaceFinPlaceDiscrDef r u).2 (hc0 r)).trans (polynomial_rings_eq_lem_148 r hr)⟩
  have h_le_hyp_14574 : ∀ u, 0 ≤ ∑ r ∈ Finset.range R, c r * h r u := fun u =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hc0 r) (infPlaceFinPlaceDiscrDef r u).1
  have h_le_hyp_2802 : ∀ u, 0 ≤ u → u < (R : ℝ) * Δ →
      ∃ r, r < R ∧ (r : ℝ) * Δ ≤ u ∧ u < (r : ℝ) * Δ + Δ := by
    intro u hu0 h_mem_hyp_98
    refine ⟨⌊u / Δ⌋₊, ?_, ?_, ?_⟩
    · exact (Nat.floor_lt (by positivity)).2 ((div_lt_iff₀ h_le_hyp_10234).2 h_mem_hyp_98)
    · exact (le_div_iff₀ h_le_hyp_10234).1 (Nat.floor_le (by positivity))
    · have := Nat.lt_floor_add_one (u / Δ)
      rw [div_lt_iff₀ h_le_hyp_10234] at this
      linarith
  have h_le_hyp_11452 : ∀ u, ∑ r ∈ Finset.range R, c r * h r u ≤ 16 := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < (R : ℝ) * Δ
    · obtain ⟨r, hr, h1, h2⟩ := h_le_hyp_2802 u hu.1 hu.2
      rw [sum_mem_lem_560 h_le_hyp_10234 hr h c h_step_hyp_8682 h1 h2]
      linarith [(hch r hr u).2, h_lt_hyp_2210 r]
    · rw [sum_eq_zero_lem_24 h_le_hyp_10234 h c h_step_hyp_8682 (by by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2⟩)]
      norm_num
  have h_step_hyp_46426 : ∀ u, (R : ℝ) * Δ ≤ u → ∑ r ∈ Finset.range R, c r * h r u = 0 := fun u hu =>
    sum_eq_zero_lem_24 h_le_hyp_10234 h c h_step_hyp_8682 (Or.inr hu)
  have h_eq_hyp_1120 : Measurable (fun u => ∑ r ∈ Finset.range R, c r * h r u) :=
    Finset.measurable_sum _ fun r _ => measurable_const.mul (h_step_hyp_53824 r)
  have h_abs_le_hyp_208 : ∀ u, |∑ r ∈ Finset.range R, c r * h r u| ≤ 16 := fun u => by
    rw [abs_of_nonneg (h_le_hyp_14574 u)]
    exact h_le_hyp_11452 u
  have h_abs_le_hyp_84 : ∀ u, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u| ≤ 2 := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < (R : ℝ) * Δ
    · obtain ⟨r, hr, h1, h2⟩ := h_le_hyp_2802 u hu.1 hu.2
      rw [integral_eq_lem_92 h_le_hyp_10234 hr τ h1 (by rw [h_step_hyp_20996]; exact h2)]
      rw [abs_of_nonneg (div_nonneg (h_log_height_le_hyp_12 r) h_le_hyp_10234.le), div_le_iff₀ h_le_hyp_10234]
      nlinarith [h_le_hyp_9018 r, h_lt_hyp_2210 r]
    · rw [convex_measure_eq_zero_lem_464 h_le_hyp_10234 τ (by by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2⟩)]
      norm_num
  have h_step_hyp_57186 : Measurable (IsSumIntegralLePred2 γ ψ u0 T Δ R τ) := by
    unfold IsSumIntegralLePred2
    refine Finset.measurable_sum _ fun r _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_Ici.inter measurableSet_Iio)
  have h_step_hyp_38258 : eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) ≤
      ENNReal.ofReal (64 * (1 / Δ) * logDef_12 u0 T) := by
    refine (sum_le_lem_1530 _ _ _).trans ?_
    calc ∑ r ∈ Finset.range R, eVariationOn (fun u => c r * h r u) (Set.Icc 0 T)
        ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (32 / Δ *
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          refine Finset.sum_le_sum fun r hrR => ?_
          refine (abs_le_lem_478 _ _ _).trans ?_
          refine le_trans (b := ENNReal.ofReal |c r| * ENNReal.ofReal (4 * core_arithmetic_eq_of_matrix_lem_476 r)) (by
            gcongr
            exact (eVariationOn.mono _ (Set.subset_univ _)).trans (h_step_hyp_33808 r)) ?_
          rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (hc0 r)]
          apply ENNReal.ofReal_le_ofReal
          rw [div_mul_eq_mul_div, le_div_iff₀ h_le_hyp_10234]
          nlinarith [h_step_hyp_48136 r (Finset.mem_range.1 hrR)]
      _ = ENNReal.ofReal (32 / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by positivity) (h_log_height_le_hyp_12 r)),
            Finset.mul_sum]
      _ ≤ ENNReal.ofReal (64 * (1 / Δ) * logDef_12 u0 T) := by
          apply ENNReal.ofReal_le_ofReal
          have : 32 / Δ * (2 * logDef_12 u0 T) ≤ 64 * (1 / Δ) * logDef_12 u0 T :=
            le_of_eq (by ring)
          exact le_trans (mul_le_mul_of_nonneg_left h_step_hyp_19612 (by positivity)) this
  have h_eq_hyp_9568 : eVariationOn (IsSumIntegralLePred2 γ ψ u0 T Δ R τ) (Set.Icc 0 T) ≤
      ENNReal.ofReal (4 * (1 / Δ) * logDef_12 u0 T) := by
    unfold IsSumIntegralLePred2
    refine (sum_le_lem_1530 _ _ _).trans ?_
    calc _ ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (2 *
            ((∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) / Δ)) :=
          Finset.sum_le_sum fun r _ => convex_measure_le_lem_140 (div_nonneg (h_log_height_le_hyp_12 r) h_le_hyp_10234.le) (h_step_hyp_46800 r)
      _ = ENNReal.ofReal (2 / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by norm_num)
            (div_nonneg (h_log_height_le_hyp_12 r) h_le_hyp_10234.le)), Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
      _ ≤ ENNReal.ofReal (4 * (1 / Δ) * logDef_12 u0 T) := by
          apply ENNReal.ofReal_le_ofReal
          have : 2 / Δ * (2 * logDef_12 u0 T) = 4 * (1 / Δ) * logDef_12 u0 T := by ring
          rw [← this]
          exact mul_le_mul_of_nonneg_left h_step_hyp_19612 (by positivity)
  have h_step_hyp_38200 : BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_step_hyp_38258
  refine ⟨h_eq_hyp_1120, h_step_hyp_38200, ?_, fun u => ⟨h_le_hyp_14574 u, h_le_hyp_11452 u⟩, ?_, ?_, ?_⟩
  · intro u hu
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · exact sum_eq_zero_lem_24 h_le_hyp_10234 h c h_step_hyp_8682 (Or.inl hu)
    · exact h_step_hyp_46426 u (by linarith)
  ·
    have hsq : ∀ a b, IntervalIntegrable (fun u => (∑ r ∈ Finset.range R, c r * h r u) ^ 2) volume a b :=
      integrable_prop_of_measurable_abs_lem_18 (h_eq_hyp_1120.pow_const 2) (K := 256) fun u => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [h_le_hyp_14574 u, h_le_hyp_11452 u]
    rw [sum_integral_mem_of_integrable_lem_2 h_le_hyp_10234 hRT hsq (fun u hu _ => by rw [h_step_hyp_46426 u hu]; norm_num)]
    calc ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ,
          (∑ r ∈ Finset.range R, c r * h r u) ^ 2
        ≤ ∑ r ∈ Finset.range R, 256 * (Δ * (u0 / (u0 + r * Δ)) ^ 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [integral_eq_lem_294 (h_step_hyp_46800 r) (g' := fun u => (c r * h r u) ^ 2) (fun u hu => by
            simp only
            rw [sum_mem_lem_560 h_le_hyp_10234 (Finset.mem_range.1 hr) h c h_step_hyp_8682 hu.1.le (by rw [← h_step_hyp_20996]; exact hu.2)])]
          calc _ ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (16 * (u0 / (u0 + r * Δ))) ^ 2 := by
                refine intervalIntegral.integral_mono_on (h_step_hyp_46800 r) ?_ intervalIntegrable_const ?_
                · exact integrable_prop_of_measurable_abs_lem_18 ((measurable_const.mul (h_step_hyp_53824 r)).pow_const 2)
                    (K := (16 * (u0 / (u0 + r * Δ))) ^ 2) (fun u => by
                      rw [abs_of_nonneg (sq_nonneg _)]
                      exact pow_le_pow_left₀ (hch r (Finset.mem_range.1 hr) u).1
                        (hch r (Finset.mem_range.1 hr) u).2 2) _ _
                · intro u _
                  exact pow_le_pow_left₀ (hch r (Finset.mem_range.1 hr) u).1
                    (hch r (Finset.mem_range.1 hr) u).2 2
            _ = 256 * (Δ * (u0 / (u0 + r * Δ)) ^ 2) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                ring
      _ = 256 * ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 256 * (Δ + u0) := by
          gcongr
          exact sum_le_lem_28 h_lt_hyp_1450 h_le_hyp_10234 R
      _ ≤ 512 * u0 := by linarith
  ·
    intro t
    have h_integrable_hyp_22 : ∀ a b, IntervalIntegrable (fun u => ∑ r ∈ Finset.range R, c r * h r u - IsSumIntegralLePred2 γ ψ u0 T Δ R τ u) volume a b :=
      integrable_prop_of_measurable_abs_lem_18 (h_eq_hyp_1120.sub h_step_hyp_57186) (K := 18) fun u => by
        have := abs_sub (∑ r ∈ Finset.range R, c r * h r u) (IsSumIntegralLePred2 γ ψ u0 T Δ R τ u)
        linarith [h_abs_le_hyp_208 u, h_abs_le_hyp_84 u]
    refine (norm_abs_le_of_integrable_lem_2 val_fld_2864 (h_integrable_hyp_22 0 T) t).trans ?_
    have h_integrable_hyp_4 : ∀ a b, IntervalIntegrable (fun u => |∑ r ∈ Finset.range R, c r * h r u -
        IsSumIntegralLePred2 γ ψ u0 T Δ R τ u|) volume a b := fun a b => (h_integrable_hyp_22 a b).abs
    rw [sum_integral_mem_of_integrable_lem_2 h_le_hyp_10234 hRT h_integrable_hyp_4 (fun u hu _ => by
      rw [h_step_hyp_46426 u hu, convex_measure_eq_zero_lem_464 h_le_hyp_10234 τ (Or.inr hu)]
      norm_num)]
    calc ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ,
          |∑ r ∈ Finset.range R, c r * h r u - IsSumIntegralLePred2 γ ψ u0 T Δ R τ u|
        ≤ ∑ r ∈ Finset.range R, 64 * β / Δ *
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' := Finset.mem_range.1 hr
          rw [integral_eq_lem_294 (h_step_hyp_46800 r) (g' := fun u => c r *
              |h r u - (∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v) / Δ|) (fun u hu => by
            simp only
            rw [sum_mem_lem_560 h_le_hyp_10234 hr' h c h_step_hyp_8682 hu.1.le (by rw [← h_step_hyp_20996]; exact hu.2),
              integral_eq_lem_92 h_le_hyp_10234 hr' τ hu.1.le hu.2, ← hc r hr', ← abs_of_nonneg (hc0 r), ← abs_mul,
              abs_of_nonneg (hc0 r)]
            congr 1
            ring)]
          rw [intervalIntegral.integral_const_mul, ← hc r hr', h_step_hyp_20996]
          have := mul_le_mul_of_nonneg_left (h_step_hyp_492 r) (hc0 r)
          linarith
      _ = 64 * β / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := (Finset.mul_sum _ _ _).symm
      _ ≤ 64 * β / Δ * (2 * logDef_12 u0 T) := by gcongr
      _ = 128 * (1 / Δ) * logDef_12 u0 T * β := by ring
  ·
    intro t ht
    have h_step_hyp_10024 : eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - IsSumIntegralLePred2 γ ψ u0 T Δ R τ u) (Set.Icc 0 T) ≤ ENNReal.ofReal (68 * (1 / Δ) * logDef_12 u0 T) := by
      refine (convex_measure_le_lem_3774 _ _ _).trans ?_
      refine (add_le_add h_step_hyp_38258 h_eq_hyp_9568).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith
    have hbv : BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - IsSumIntegralLePred2 γ ψ u0 T Δ R τ u) (Set.Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_step_hyp_10024
    have h_abs_sum_mem_hyp_2 : ∀ u ∈ Set.Icc 0 T, |∑ r ∈ Finset.range R, c r * h r u - IsSumIntegralLePred2 γ ψ u0 T Δ R τ u| ≤ 18 :=
      fun u _ => by
        have := abs_sub (∑ r ∈ Finset.range R, c r * h r u) (IsSumIntegralLePred2 γ ψ u0 T Δ R τ u)
        linarith [h_abs_le_hyp_208 u, h_abs_le_hyp_84 u]
    refine (norm_abs_le_of_measurable_lem_2 val_fld_2864 (h_eq_hyp_1120.sub h_step_hyp_57186) hbv h_abs_sum_mem_hyp_2 ht).trans ?_
    have h_step_hyp_868 : (eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - IsSumIntegralLePred2 γ ψ u0 T Δ R τ u) (Set.Icc 0 T)).toReal ≤ 68 * (1 / Δ) * logDef_12 u0 T :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) h_step_hyp_10024
    have hmM : 1 ≤ (1 / Δ) * logDef_12 u0 T := by
      have : 1 ≤ 1 / Δ := by rw [le_div_iff₀ h_le_hyp_10234]; linarith
      nlinarith
    rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
    have e1 : 208 * (1 / Δ) * logDef_12 u0 T = 208 * ((1 / Δ) * logDef_12 u0 T) := by ring
    have e2 : 68 * (1 / Δ) * logDef_12 u0 T = 68 * ((1 / Δ) * logDef_12 u0 T) := by ring
    rw [e1]
    rw [e2] at h_step_hyp_868
    show 2 * (2 * 18 + (eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - IsSumIntegralLePred2 γ ψ u0 T Δ R τ u) (Set.Icc 0 T)).toReal) ≤ 208 * ((1 / Δ) * logDef_12 u0 T)
    linarith

end ArtinDedekindLSeries.ConvexMeasureNs374
