module

public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLogPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs374MeasurableEqZero
public import Proofs.ConvexMeasure.ConvexMeasureNs374MeasurableAbsLe

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_log_norm_lem_2 {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 C1 δ γ : ℝ} {ψ : G → ℂ}
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (hη : 0 < η) (h_le_hyp_5230 : η ≤ β) (h_le_hyp_12356 : β ≤ 1 / 16) (h_le_hyp_8892 : 4 * β ≤ Δ)
    (h_abs_le_hyp_96 : Δ ≤ 1 / 4) (hε : 0 < ε) (h_step_hyp_14102 : ε < 1 / 8) (hc1 : 0 < c1) (hδ : 0 ≤ δ)
    (hu0 : 1 ≤ 2 * ε * T) (h_log_hyp_348 : 4 * Real.log (1 / ε + 1) ≤ T)
    (h_step_hyp_20040 : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (h_step_hyp_53272 : ∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0)
    (h_measurable_hyp_72 : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    {r : ℕ} (hr : (r : ℝ) * Δ + Δ ≤ T) (τ : G)
    (h_card_eq_hyp_2 : ∀ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊) :
    (∀ s : ℕ, 0 ≤ coreArithmeticDef_892 φ η β ε T Δ γ ψ τ r * expDef_62 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) ∧
      ∑ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ, coreArithmeticDef_892 φ η β ε T Δ γ ψ τ r * expDef_62 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) ≤ 1 ∧
      ∑ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ, coreArithmeticDef_892 φ η β ε T Δ γ ψ τ r * expDef_62 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
          ((expDef_54 ε T Δ r : ℝ) ^ 2 * Real.exp (-((s : ℝ) * η)) *
              (C1 * Real.log (expDef_54 ε T Δ r) + δ * T) +
            sumIntegralDef_10 T (convexMeasureDef_786 η φ τ (expDef_54 ε T Δ r) s) *
              mass_2 T (convexMeasureDef_786 η φ τ (expDef_54 ε T Δ r) s) / Fintype.card G) ≤
        expDef_62 ε T Δ c1 ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 *
          ((2 * ε * T / (2 * ε * T + r * Δ)) ^ 2 +
            ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) *
          (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) := by
  classical
  have h_ne_zero_hyp_1696 : 0 < β := lt_of_lt_of_le hη h_le_hyp_5230
  have hΔ : 0 < Δ := by linarith
  have val_fld_2864 : 0 < T := by nlinarith
  have hr0 : (0 : ℝ) ≤ r * Δ := by positivity
  have h_mem_hyp_1330 : (r : ℝ) * Δ ≤ T := by linarith
  obtain ⟨hn1, hn2, coeff_ne_zero_of_val_lem, h_le_hyp_14726, diff_on_diff_exists_lem_8, h_lt_hyp_926, h_step_hyp_24042, h_step_hyp_6124⟩ :=
    convex_measure_prop_of_log_exp_lem_2 (φ := φ) (c1 := c1) hη h_le_hyp_5230 h_le_hyp_12356 hε h_step_hyp_14102 hc1 hΔ hu0 h_log_hyp_348 h_step_hyp_20040 h_measurable_hyp_72 h_mem_hyp_1330 τ
  have h_ne_zero_hyp_1598 : ∀ k, 0 ≤ coreArithmeticDef_2360 φ ε T Δ τ r k := fun k => (h_step_hyp_20040 _ _ _ _).1
  have h_lt_hyp_204 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → coreArithmeticDef_2360 φ ε T Δ τ r k = 0 :=
    fun k hk => h_step_hyp_53272 _ _ _ _ hk
  obtain ⟨h_step_hyp_53824, h_step_hyp_32836, h_step_hyp_8682, h_step_hyp_50428, h_step_hyp_33808, h_step_hyp_16798, h_step_hyp_492, h_log_abs_mem_hyp⟩ :=
    measurable_eq_zero_lem_22 (a := (r : ℝ) * Δ) hη h_le_hyp_5230 h_le_hyp_8892 (by linarith) hr0 h_ne_zero_hyp_1598 h_lt_hyp_204
  obtain ⟨htm, val_prod_le_lem_4, -, -⟩ := cont_subset_lem_2 hψ (γ := γ) (u0 := 2 * ε * T) (by linarith) val_fld_2864.le τ
  have h_exp_hyp_164 : Real.exp (Δ / 2) ≤ 73 / 64 := by
    have h1 : |Δ / 2| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
    have h2 := Real.abs_exp_sub_one_sub_id_le h1
    have h3 := le_abs_self (Real.exp (Δ / 2) - 1 - Δ / 2)
    nlinarith
  set n : ℝ := (expDef_54 ε T Δ r : ℝ) with hn
  set core_arithmetic_eq_of_matrix_lem_476 := sumDef_600 η β (coreArithmeticDef_2360 φ ε T Δ τ r) with h_step_hyp_34552
  set N := expDef_62 ε T Δ c1 with h_step_hyp_57466
  set b := 2 * ε * T / (2 * ε * T + r * Δ) with h_step_hyp_54758
  set I := ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, expSumDef_4 η β ((r : ℝ) * Δ) Δ
    (coreArithmeticDef_2360 φ ε T Δ τ r) u with h_step_hyp_26416
  set W := ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ (2 * ε * T) T τ u with h_eq_hyp_5796
  have polynomial_rings_eq_lem_496 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by rw [h_step_hyp_54758, div_le_one (by positivity)]; linarith
  have core_arithmetic_le_lem_1142 : 0 < n := lt_of_lt_of_le (Real.exp_pos _) coeff_ne_zero_of_val_lem
  have h_le_hyp_3954 : 1 ≤ n := le_trans (Real.one_le_exp (by positivity)) coeff_ne_zero_of_val_lem
  have val_fld_4070 : 0 < N := by rw [h_step_hyp_57466]; unfold expDef_62; positivity
  have h_ideal_norm_ideal_lt_hyp_4 : 0 < I := lt_of_lt_of_le (by positivity) h_step_hyp_16798
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := intervalIntegral.integral_nonneg (by nlinarith) (fun u _ => (val_prod_le_lem_4 u).1)
  have hW : W ≤ 2 * b * Δ := by
    have hI : IntervalIntegrable (target γ ψ (2 * ε * T) T τ) MeasureTheory.volume
        ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ) := by
      refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun htm.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun u => ?_
      show ‖target γ ψ (2 * ε * T) T τ u‖ ≤ ‖(2 : ℝ)‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (val_prod_le_lem_4 u).1]
      have h1 := (val_prod_le_lem_4 u).2
      have h2 : 2 * ε * T / (2 * ε * T + max u 0) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_right u 0]
      norm_num; linarith
    calc W ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, 2 * b := by
          refine intervalIntegral.integral_mono_on (by nlinarith) hI intervalIntegrable_const ?_
          intro u hu
          refine (val_prod_le_lem_4 u).2.trans ?_
          have h1 : (r : ℝ) * Δ ≤ max u 0 := le_trans hu.1 (le_max_left _ _)
          have h2 : 2 * ε * T / (2 * ε * T + max u 0) ≤ b :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          linarith
      _ = 2 * b * Δ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcc : coreArithmeticDef_892 φ η β ε T Δ γ ψ τ r = W / I := rfl
  set cc := coreArithmeticDef_892 φ η β ε T Δ γ ψ τ r with h_step_hyp_51028
  have h_step_hyp_42596 : 0 ≤ cc := by rw [hcc]; exact div_nonneg h_prod_ne_zero_hyp_6 h_ideal_norm_ideal_lt_hyp_4.le
  have h_le_hyp_10624 : cc * core_arithmetic_eq_of_matrix_lem_476 ≤ 16 * b := by
    have h1 : core_arithmetic_eq_of_matrix_lem_476 * Δ ≤ 8 * I := by linarith [h_step_hyp_16798]
    have h2 : cc * (core_arithmetic_eq_of_matrix_lem_476 * Δ) ≤ cc * (8 * I) := mul_le_mul_of_nonneg_left h1 h_step_hyp_42596
    have h3 : cc * (8 * I) = 8 * W := by rw [hcc]; field_simp
    have h4 : cc * core_arithmetic_eq_of_matrix_lem_476 * Δ ≤ 16 * b * Δ := by linarith [h2, h3, hW]
    exact le_of_mul_le_mul_right h4 hΔ
  have h_le_hyp_14028 : cc * n * c1 ≤ 16 * b * η := by
    have h1 : cc * (c1 * n) ≤ cc * (η * core_arithmetic_eq_of_matrix_lem_476) := mul_le_mul_of_nonneg_left h_step_hyp_24042 h_step_hyp_42596
    have h2 : cc * (η * core_arithmetic_eq_of_matrix_lem_476) = η * (cc * core_arithmetic_eq_of_matrix_lem_476) := by ring
    have h3 : η * (cc * core_arithmetic_eq_of_matrix_lem_476) ≤ η * (16 * b) := mul_le_mul_of_nonneg_left h_le_hyp_10624 hη.le
    linarith
  have hw0 : ∀ s : ℕ, 0 ≤ cc * N * Real.exp ((s : ℝ) * η / 2) := fun s =>
    mul_nonneg (mul_nonneg h_step_hyp_42596 val_fld_4070.le) (Real.exp_pos _).le
  have hsS : ∀ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ, (r : ℝ) * Δ ≤ (s : ℝ) * η := by
    intro s hs
    unfold IsConvexMeasureLePred52 at hs
    exact (Finset.mem_filter.1 hs).2.1
  have h_step_hyp_43256 : N * (Δ / η * Real.exp (((r : ℝ) * Δ + Δ) / 2)) =
      c1 * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε) * Real.exp (Δ / 2) /
        (40 * b * η) := by
    rw [show ((r : ℝ) * Δ + Δ) / 2 = (r : ℝ) * Δ / 2 + Δ / 2 by ring, Real.exp_add, h_step_hyp_57466]
    unfold expDef_62
    field_simp
  have h_sum_le_hyp_114 : ∑ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) ≤ 1 := by
    rw [← Finset.mul_sum]
    calc cc * N * ∑ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ, Real.exp ((s : ℝ) * η / 2)
        ≤ cc * N * (Δ / η * Real.exp (((r : ℝ) * Δ + Δ) / 2)) :=
          mul_le_mul_of_nonneg_left h_log_abs_mem_hyp (mul_nonneg h_step_hyp_42596 val_fld_4070.le)
      _ = cc * (c1 * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε)) *
            Real.exp (Δ / 2) / (40 * b * η) := by rw [mul_assoc cc N, h_step_hyp_43256]; ring
      _ ≤ cc * (c1 * n) * Real.exp (Δ / 2) / (40 * b * η) := by
          gcongr
      _ ≤ 16 * b * η * Real.exp (Δ / 2) / (40 * b * η) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith [h_le_hyp_14028]) (Real.exp_pos _).le
      _ = 2 / 5 * Real.exp (Δ / 2) := by field_simp; ring
      _ ≤ 1 := by linarith
  refine ⟨hw0, h_sum_le_hyp_114, ?_⟩
  have h_log_eq_hyp_6 : 0 < Real.log (2 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have h_step_hyp_61424 : 0 ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1 := by
    have h1 : 0 ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) :=
      mul_nonneg (abs_nonneg _) (by positivity)
    have h2 : 0 ≤ δ * T := mul_nonneg hδ val_fld_2864.le
    linarith
  set X := |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1 with h_step_hyp_53260
  have h_log_le_hyp_1000 : 0 ≤ Real.log n := Real.log_nonneg h_le_hyp_3954
  have h_abs_hyp_36 : ∀ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ,
      n ^ 2 * Real.exp (-((s : ℝ) * η)) * (C1 * Real.log n + δ * T) +
          sumIntegralDef_10 T (convexMeasureDef_786 η φ τ (expDef_54 ε T Δ r) s) *
            mass_2 T (convexMeasureDef_786 η φ τ (expDef_54 ε T Δ r) s) / Fintype.card G ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) * X := by
    intro s hs
    obtain ⟨hcs, h_sum_le_hyp_64, hci, h_step_hyp_19806⟩ := exp_integral_ne_zero_lem hη hr0 h_ne_zero_hyp_1598 h_lt_hyp_204 hs (T := T) (by linarith)
    have mvpoly_poly_supp_mem_lem_114 : ∀ τ' u, convexMeasureDef_786 η φ τ (expDef_54 ε T Δ r) s τ' u =
        if τ = τ' then coreArithmeticDef_2130 η (coreArithmeticDef_2360 φ ε T Δ τ r) s u else 0 := by
      intro τ' u
      unfold convexMeasureDef_786
      by_cases h : τ = τ'
      · subst h
        rw [if_pos rfl, if_pos rfl, h_card_eq_hyp_2 s hs]
        rfl
      · rw [if_neg h, if_neg h]
    have h_step_hyp_51080 : sumIntegralDef_10 T (convexMeasureDef_786 η φ τ (expDef_54 ε T Δ r) s) =
        ∫ u in (0 : ℝ)..T, coreArithmeticDef_2130 η (coreArithmeticDef_2360 φ ε T Δ τ r) s u * Real.exp (-u) := by
      unfold sumIntegralDef_10
      simp_rw [mvpoly_poly_supp_mem_lem_114]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ h
        simp [Ne.symm h]
      · intro h
        exact absurd (Finset.mem_univ τ) h
    have val_fld_1746 : mass_2 T (convexMeasureDef_786 η φ τ (expDef_54 ε T Δ r) s) =
        ∫ u in (0 : ℝ)..T, coreArithmeticDef_2130 η (coreArithmeticDef_2360 φ ε T Δ τ r) s u := by
      unfold mass_2
      simp_rw [mvpoly_poly_supp_mem_lem_114]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ h
        simp [Ne.symm h]
      · intro h
        exact absurd (Finset.mem_univ τ) h
    rw [h_step_hyp_51080, val_fld_1746]
    have h_eq_hyp_2542 : 0 ≤ ∫ u in (0 : ℝ)..T, coreArithmeticDef_2130 η (coreArithmeticDef_2360 φ ε T Δ τ r) s u :=
      intervalIntegral.integral_nonneg val_fld_2864.le (fun u _ => h_sum_le_hyp_64 u)
    have h_integral_le_hyp_2 : 0 ≤ ∫ u in (0 : ℝ)..T, coreArithmeticDef_2130 η (coreArithmeticDef_2360 φ ε T Δ τ r) s u * Real.exp (-u) :=
      intervalIntegral.integral_nonneg val_fld_2864.le (fun u _ => mul_nonneg (h_sum_le_hyp_64 u) (Real.exp_pos _).le)
    have h_ne_zero_hyp_608 : 0 ≤ η * core_arithmetic_eq_of_matrix_lem_476 := by positivity
    have core_arithmetic_eq_lem_4516 : 0 < Real.exp (-((s : ℝ) * η)) := Real.exp_pos _
    have hdiag : (∫ u in (0 : ℝ)..T, coreArithmeticDef_2130 η (coreArithmeticDef_2360 φ ε T Δ τ r) s u * Real.exp (-u)) *
        (∫ u in (0 : ℝ)..T, coreArithmeticDef_2130 η (coreArithmeticDef_2360 φ ε T Δ τ r) s u) ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) := by
      calc _ ≤ (Real.exp (-((s : ℝ) * η)) * (η * core_arithmetic_eq_of_matrix_lem_476)) * (η * core_arithmetic_eq_of_matrix_lem_476) :=
            mul_le_mul h_step_hyp_19806 hci h_eq_hyp_2542 (by positivity)
        _ = Real.exp (-((s : ℝ) * η)) * (η * core_arithmetic_eq_of_matrix_lem_476) ^ 2 := by ring
        _ ≤ Real.exp (-((s : ℝ) * η)) * n ^ 2 := by
            gcongr
        _ = _ := by ring
    have h_card_hyp_100 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    have h_step_hyp_36732 : (∫ u in (0 : ℝ)..T, coreArithmeticDef_2130 η (coreArithmeticDef_2360 φ ε T Δ τ r) s u * Real.exp (-u)) *
        (∫ u in (0 : ℝ)..T, coreArithmeticDef_2130 η (coreArithmeticDef_2360 φ ε T Δ τ r) s u) / Fintype.card G ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) :=
      (div_le_self (mul_nonneg h_integral_le_hyp_2 h_eq_hyp_2542) h_card_hyp_100).trans hdiag
    have h_sum_hyp_8 : C1 * Real.log n ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C1) h_log_le_hyp_1000).trans
        (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (abs_nonneg _))
    have hne2 : 0 ≤ n ^ 2 * Real.exp (-((s : ℝ) * η)) := by positivity
    have := mul_le_mul_of_nonneg_left (show C1 * Real.log n + δ * T ≤
      |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T by linarith) hne2
    have matrix_linear_eq_lem_5150 : n ^ 2 * Real.exp (-((s : ℝ) * η)) * X = n ^ 2 * Real.exp (-((s : ℝ) * η)) *
        (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T) +
          n ^ 2 * Real.exp (-((s : ℝ) * η)) := by rw [h_step_hyp_53260]; ring
    linarith [this, h_step_hyp_36732, matrix_linear_eq_lem_5150]
  have h_mem_hyp_1054 : ((IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp ((r : ℝ) * Δ / 2) ≤
      ∑ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ, Real.exp ((s : ℝ) * η / 2) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun s hs =>
      Real.exp_le_exp.2 (by linarith [hsS s hs])
  have hcard : ((IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ).card : ℝ) ≤ Δ / η * Real.exp (Δ / 2) := by
    have h1 := h_mem_hyp_1054.trans h_log_abs_mem_hyp
    rw [show ((r : ℝ) * Δ + Δ) / 2 = (r : ℝ) * Δ / 2 + Δ / 2 by ring, Real.exp_add] at h1
    have h2 : 0 < Real.exp ((r : ℝ) * Δ / 2) := Real.exp_pos _
    have h3 : ((IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp ((r : ℝ) * Δ / 2) ≤
        (Δ / η * Real.exp (Δ / 2)) * Real.exp ((r : ℝ) * Δ / 2) := by linarith
    exact le_of_mul_le_mul_right h3 h2
  have h_sum_mem_hyp_136 : ∑ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ, Real.exp (-((s : ℝ) * η / 2)) ≤
      Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) := by
    calc _ ≤ (IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ).card • Real.exp (-((r : ℝ) * Δ / 2)) :=
          Finset.sum_le_card_nsmul _ _ _ fun s hs => Real.exp_le_exp.2 (by linarith [hsS s hs])
      _ = ((IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp (-((r : ℝ) * Δ / 2)) :=
          nsmul_eq_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  have val_fld_1674 : b * n * Real.exp (-((r : ℝ) * Δ / 2)) ≤
      Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2)) := by
    have h1 : b * n * Real.exp (-((r : ℝ) * Δ / 2)) ≤
        b * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε + 1) *
          Real.exp (-((r : ℝ) * Δ / 2)) := by gcongr
    have h2 : Real.exp ((r : ℝ) * Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : b * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε + 1) *
        Real.exp (-((r : ℝ) * Δ / 2)) = Real.exp (ε * T) * b ^ 2 / ε *
          (Real.exp ((r : ℝ) * Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) +
            b * Real.exp (-((r : ℝ) * Δ / 2)) := by ring
    rw [h3, h2, mul_one] at h1
    have h4 : b * Real.exp (-((r : ℝ) * Δ / 2)) ≤ Real.exp (-((r : ℝ) * Δ / 2)) := by
      have := Real.exp_pos (-((r : ℝ) * Δ / 2))
      nlinarith
    linarith
  have h_step_hyp_61822 : N * Δ / c1 * (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2))) =
      N ^ 2 * (40 * Δ ^ 2 / c1 ^ 2) *
        (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) := by
    rw [Real.exp_neg (ε * T), h_step_hyp_57466]
    unfold expDef_62
    field_simp
  have h_le_hyp_5954 : cc * n ≤ 16 * b * η / c1 := by rw [le_div_iff₀ hc1]; linarith [h_le_hyp_14028]
  have h_ne_zero_hyp_604 : 0 ≤ N * n * X * (Δ / η) * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) := by
    positivity
  have h_step_hyp_35954 : cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) ≤
      N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 *
        (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by
    calc cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)))
        = (cc * n) * (N * n * X * (Δ / η) * Real.exp (Δ / 2) *
            Real.exp (-((r : ℝ) * Δ / 2))) := by ring
      _ ≤ (16 * b * η / c1) * (N * n * X * (Δ / η) * Real.exp (Δ / 2) *
            Real.exp (-((r : ℝ) * Δ / 2))) := mul_le_mul_of_nonneg_right h_le_hyp_5954 h_ne_zero_hyp_604
      _ = 16 * Real.exp (Δ / 2) * X * (N * Δ / c1) * (b * n * Real.exp (-((r : ℝ) * Δ / 2))) := by
          field_simp
      _ ≤ 16 * Real.exp (Δ / 2) * X * (N * Δ / c1) *
            (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2))) := by
          gcongr
      _ = 16 * Real.exp (Δ / 2) * X * (N * Δ / c1 *
            (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2)))) := by ring
      _ = 16 * Real.exp (Δ / 2) * X * (N ^ 2 * (40 * Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2)))) := by rw [h_step_hyp_61822]
      _ = (640 * Real.exp (Δ / 2)) * (N ^ 2 * (Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by ring
      _ ≤ 730 * (N ^ 2 * (Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by
          gcongr
          linarith
      _ = _ := by ring
  calc ∑ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) *
        (n ^ 2 * Real.exp (-((s : ℝ) * η)) * (C1 * Real.log n + δ * T) +
          sumIntegralDef_10 T (convexMeasureDef_786 η φ τ (expDef_54 ε T Δ r) s) *
            mass_2 T (convexMeasureDef_786 η φ τ (expDef_54 ε T Δ r) s) / Fintype.card G)
      ≤ ∑ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) *
          (n ^ 2 * Real.exp (-((s : ℝ) * η)) * X) :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (h_abs_hyp_36 s hs) (hw0 s)
    _ = cc * N * (n ^ 2 * X) * ∑ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ, Real.exp (-((s : ℝ) * η / 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h : Real.exp ((s : ℝ) * η / 2) * Real.exp (-((s : ℝ) * η)) =
            Real.exp (-((s : ℝ) * η / 2)) := by rw [← Real.exp_add]; ring_nf
        calc _ = cc * N * (n ^ 2 * X) * (Real.exp ((s : ℝ) * η / 2) * Real.exp (-((s : ℝ) * η))) := by
              ring
          _ = _ := by rw [h]
    _ ≤ cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) :=
        mul_le_mul_of_nonneg_left h_sum_mem_hyp_136 (by positivity)
    _ ≤ _ := h_step_hyp_35954

end ArtinDedekindLSeries.ConvexMeasureNs374
