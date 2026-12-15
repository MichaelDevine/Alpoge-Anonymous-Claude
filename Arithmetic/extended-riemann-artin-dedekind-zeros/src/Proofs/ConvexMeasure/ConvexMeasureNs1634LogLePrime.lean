module

public import Proofs.ConvexMeasure.ConvexMeasureNs1634LocalLogLtPred4
public import Proofs.ConvexMeasure.ConvexMeasureNs1634LogEventually16

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace ArtinDedekindLSeries.ConvexMeasureNs1634

open SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_le_of_prime_abs_lem (E : SchemesCurvesNs564 L) {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (ha : 0 < a₀) (hnn : ∀ k τ u, 0 ≤ S k τ u) (log_height_abs_le_lem : ∀ k τ u, ∃ m : ℕ, S k τ u = m)
    (h_sum_hyp_90 : ∀ τ u, ∑ k, S k τ u ≤ n)
    (hsupp : ∀ k τ u, S k τ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁))
    (h_exists_hyp_250 : ∀ τ, ∃ s : Finset ℝ, s.card ≤ J ∧
      ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u')
    (m : ℕ) :
    ∑ k, artinGaloisDef_168 m (fun τ => IsLogLtPred4 a₀ (S k τ)) (E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k))) ≤
      Fintype.card (L ≃ₐ[ℚ] L) * n * (E.CoreArithmeticNs2718 * E.g.η + J * (E.artinGaloisDef_610 + 2 * E.g.η)) := by
  classical
  choose s hs finrank_le_lem_260 using h_exists_hyp_250
  have hβ := E.g.val_fld_5168
  have hη := E.g.val_fld_6058
  have h_eq_hyp_4 : 0 ≤ E.artinGaloisDef_610 := mul_nonneg (by
    have : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.prop_fld_1156
    linarith) hη.le
  have hpos : ∀ j, 0 < E.expDef_24 j := fun j => mul_pos hβ (Real.exp_pos _)
  have hAs : ∀ k τ d μ, (IsLogLtPred4 a₀ (S k τ) d μ : ℝ) ≠ 0 → E.g.β < μ ∧ μ ≤ E.expDef_24 E.CoreArithmeticNs2718 := by
    intro k τ d μ coeff_ne_zero_of_val_lem
    have hμ : 0 < μ := by
      by_contra hle
      apply coeff_ne_zero_of_val_lem
      unfold IsLogLtPred4
      rw [if_neg (fun h' => hle h'.1)]
      simp
    rw [log_lt_lem_38 hμ] at coeff_ne_zero_of_val_lem
    have hS : S k τ (Real.log (a₀ / μ)) ≠ 0 := by
      intro h0
      apply coeff_ne_zero_of_val_lem
      rw [h0, if_neg (not_lt.2 (Nat.cast_nonneg d))]
    obtain ⟨h1, h2⟩ := hsupp k τ _ hS
    have h_exp_le_hyp_42 : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
      field_simp
    rw [h_exp_le_hyp_42] at h1 h2
    exact ⟨h1, h2.trans (ConvexMeasureNs1634.exp_le_lem_588 E (Nat.sub_le _ _))⟩
  have hBs : ∀ k τ d μ, (E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ : ℝ) ≠ 0 → E.g.β < μ ∧ μ ≤ E.expDef_24 E.CoreArithmeticNs2718 := by
    intro k τ d μ coeff_ne_zero_of_val_lem
    by_cases hμ : ∃ j < E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 j
    · obtain ⟨j, hj, h_log_height_le_hyp_6⟩ := hμ
      exact ConvexMeasureNs1634.convex_measure_subset_lem_10 E hj h_log_height_le_hyp_6
    · push_neg at hμ
      exact absurd (ConvexMeasureNs1634.convex_measure_eq_zero_lem_214 E _ τ d hμ) coeff_ne_zero_of_val_lem
  have h_abs_le_hyp_240 : ∀ k τ d μ, 0 ≤ (IsLogLtPred4 a₀ (S k τ) d μ : ℝ) ∧ (IsLogLtPred4 a₀ (S k τ) d μ : ℝ) ≤ 1 := by
    intro k τ d μ
    unfold IsLogLtPred4
    split_ifs <;> simp
  have h_mem_hyp_3832 : ∀ k τ d μ, 0 ≤ (E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ : ℝ) ∧
      (E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ : ℝ) ≤ 1 := by
    intro k τ d μ
    by_cases hμ : ∃ j < E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 j
    · obtain ⟨j, hj, h_log_height_le_hyp_6⟩ := hμ
      rw [ConvexMeasureNs1634.convex_measure_lt_lem_232 E _ τ d hj h_log_height_le_hyp_6]
      split_ifs <;> norm_num
    · push_neg at hμ
      rw [ConvexMeasureNs1634.convex_measure_eq_zero_lem_214 E _ τ d hμ]
      norm_num
  have habs : ∀ x : ℝ, 0 ≤ x ∧ x ≤ 1 → |x| ≤ 1 := fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2
  have h_measurable_hyp_14 : ∀ k τ d, AEStronglyMeasurable (fun μ => (IsLogLtPred4 a₀ (S k τ) d μ : ℝ))
      (volume.restrict (Set.Ioi 0)) := by
    intro k τ d
    refine (measurable_log_eq_lem_2 (b := 0) ha (finrank_le_lem_260 τ k)
      (fun x => if (d : ℝ) < x then (1 : ℝ) else 0)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
    simp only [sub_zero]
    rw [log_lt_lem_38 hμ]
  have val_fld_3706 : ∀ k τ d, AEStronglyMeasurable (fun μ => (E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ : ℝ))
      (volume.restrict (Set.Ioi 0)) := by
    intro k τ d
    refine (Measurable.coe_nnreal_real ?_).aestronglyMeasurable
    show Measurable fun μ => ∑ j ∈ Finset.range E.CoreArithmeticNs2718,
      (if d < logExpDef_2 E a₀ (S k) τ j then (E.artinGaloisDef_566 j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hd : d < logExpDef_2 E a₀ (S k) τ j
    · simp only [hd, if_true]
      exact measurable_one.indicator (ConvexMeasureNs1634.measurable_eq_lem_42 E j)
    · simp only [hd, if_false]
      exact measurable_const
  have prop_fld_1970 : ∀ k τ d, IntegrableOn (fun μ => (IsLogLtPred4 a₀ (S k τ) d μ : ℝ) * IsLogLtPred4 a₀ (S k τ) d μ / μ)
      (Set.Ioi 0) := fun k τ d => integrable_eq_of_measurable_abs_lem hβ (h_measurable_hyp_14 k τ d) (h_measurable_hyp_14 k τ d)
        (fun μ => habs _ (h_abs_le_hyp_240 k τ d μ)) (fun μ => habs _ (h_abs_le_hyp_240 k τ d μ)) (hAs k τ d)
  have h_ne_zero_hyp_1932 : ∀ k τ d, IntegrableOn (fun μ => (E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ : ℝ) *
      E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ / μ) (Set.Ioi 0) := fun k τ d => integrable_eq_of_measurable_abs_lem hβ (val_fld_3706 k τ d)
        (val_fld_3706 k τ d) (fun μ => habs _ (h_mem_hyp_3832 k τ d μ)) (fun μ => habs _ (h_mem_hyp_3832 k τ d μ)) (hBs k τ d)
  have hab : ∀ k τ d, IntegrableOn (fun μ => (IsLogLtPred4 a₀ (S k τ) d μ : ℝ) *
      E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ / μ) (Set.Ioi 0) := fun k τ d => integrable_eq_of_measurable_abs_lem hβ (h_measurable_hyp_14 k τ d)
        (val_fld_3706 k τ d) (fun μ => habs _ (h_abs_le_hyp_240 k τ d μ)) (fun μ => habs _ (h_mem_hyp_3832 k τ d μ)) (hAs k τ d)
  have h_diff_on_diff_hyp_6 : ∀ k τ d, IntegrableOn (fun μ => ((IsLogLtPred4 a₀ (S k τ) d μ : ℝ) -
      E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ) ^ 2 / μ) (Set.Ioi 0) := by
    intro k τ d
    refine (((prop_fld_1970 k τ d).add (h_ne_zero_hyp_1932 k τ d)).sub ((hab k τ d).const_mul 2)).congr (ae_of_all _ fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  set good : (L ≃ₐ[ℚ] L) → Finset ℕ := fun τ => (Finset.range E.CoreArithmeticNs2718).filter (fun j =>
    ∀ v ∈ s τ, v < Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ∨ Real.log (a₀ / E.expDef_24 j) < v) with h_step_hyp_58940
  set R : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ μ =>
    (n : ℝ) * ((Set.Ioc E.g.β (E.expDef_24 E.CoreArithmeticNs2718)).indicator (1 : ℝ → ℝ) μ * 1 / μ) -
      ∑ j ∈ good τ, (n : ℝ) * ((Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610)).indicator
        (1 : ℝ → ℝ) μ * 1 / μ) with hR
  have h_integrable_hyp_56 : ∀ τ, IntegrableOn (R τ) (Set.Ioi 0) := fun τ =>
    ((integrable_eq_lem_92 hβ).const_mul _).sub
      (integrable_finset_sum _ fun j _ => (integrable_eq_lem_92 (hpos j)).const_mul _)
  have matrix_linear_exists_lem_288 : ∀ τ, ∀ μ ∈ Set.Ioi (0 : ℝ), ∑ k, ∑ d ∈ Finset.range m,
      ((IsLogLtPred4 a₀ (S k τ) d μ : ℝ) - E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ) ^ 2 / μ ≤ R τ μ := by
    intro τ μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have key : ∑ k, ∑ d ∈ Finset.range m,
        ((IsLogLtPred4 a₀ (S k τ) d μ : ℝ) - E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ) ^ 2 ≤
        (n : ℝ) * (Set.Ioc E.g.β (E.expDef_24 E.CoreArithmeticNs2718)).indicator (1 : ℝ → ℝ) μ -
          ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610)).indicator
            (1 : ℝ → ℝ) μ := by
      by_cases hg : ∃ j₀ ∈ good τ, μ ∈ E.artinGaloisDef_566 j₀
      · obtain ⟨j₀, prop_fld_236, h_log_height_le_hyp_6⟩ := hg
        have h_lt_hyp_2126 : j₀ < E.CoreArithmeticNs2718 := Finset.mem_range.1 (Finset.mem_filter.1 prop_fld_236).1
        have core_arithmetic_eq_lem_15176 := (Finset.mem_filter.1 prop_fld_236).2
        have witt_subspace_eq_zero_lem_174 : ∀ k d, ((IsLogLtPred4 a₀ (S k τ) d μ : ℝ) - E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ) = 0 := by
          intro k d
          rw [log_lt_lem_38 hμ0, ConvexMeasureNs1634.convex_measure_lt_lem_232 E _ τ d h_lt_hyp_2126 h_log_height_le_hyp_6]
          have hc := log_eq_lem_216 (a₀ := a₀) (log_height_abs_le_lem k) h_log_height_le_hyp_6 (ConvexMeasureNs1634.log_mem_of_exp_lem E ha (finrank_le_lem_260 τ k) core_arithmetic_eq_lem_15176 h_log_height_le_hyp_6)
          rw [← hc]
          by_cases hd : d < logExpDef_2 E a₀ (S k) τ j₀ <;> simp [hd]
        have hL : ∑ k, ∑ d ∈ Finset.range m,
            ((IsLogLtPred4 a₀ (S k τ) d μ : ℝ) - E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => by rw [witt_subspace_eq_zero_lem_174 k d]; norm_num
        have hmem : μ ∈ Set.Ioc E.g.β (E.expDef_24 E.CoreArithmeticNs2718) := ConvexMeasureNs1634.convex_measure_subset_lem_10 E h_lt_hyp_2126 h_log_height_le_hyp_6
        have hsum : ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610)).indicator
            (1 : ℝ → ℝ) μ = n := by
          rw [Finset.sum_eq_single j₀]
          · rw [← ConvexMeasureNs1634.exp_mono_eq_lem_2 E, Set.indicator_of_mem h_log_height_le_hyp_6, Pi.one_apply, mul_one]
          · intro j _ coeff_ne_zero_of_val_lem
            rw [← ConvexMeasureNs1634.exp_mono_eq_lem_2 E, Set.indicator_apply,
              if_neg (fun h' => coeff_ne_zero_of_val_lem (ConvexMeasureNs1634.convex_measure_eq_lem_1324 E h' h_log_height_le_hyp_6)), mul_zero]
          · intro h'
            exact absurd prop_fld_236 h'
        rw [hL, hsum, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, sub_self]
      · push_neg at hg
        have hsum : ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610)).indicator
            (1 : ℝ → ℝ) μ = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [← ConvexMeasureNs1634.exp_mono_eq_lem_2 E, Set.indicator_apply, if_neg (hg j hj), mul_zero]
        rw [hsum, sub_zero]
        by_cases hmem : μ ∈ Set.Ioc E.g.β (E.expDef_24 E.CoreArithmeticNs2718)
        · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          have hle : ∀ k d, ((IsLogLtPred4 a₀ (S k τ) d μ : ℝ) - E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ) ^ 2 ≤
              (IsLogLtPred4 a₀ (S k τ) d μ : ℝ) := by
            intro k d
            have hBA : (E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ : ℝ) ≤ IsLogLtPred4 a₀ (S k τ) d μ := by
              by_cases hp : ∃ j < E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 j
              · obtain ⟨j, hj, h_log_height_le_hyp_6⟩ := hp
                rw [ConvexMeasureNs1634.convex_measure_lt_lem_232 E _ τ d hj h_log_height_le_hyp_6, log_lt_lem_38 hμ0]
                have hf := log_le_lem_1530 (a₀ := a₀) (hnn k) τ h_log_height_le_hyp_6
                by_cases hd : d < logExpDef_2 E a₀ (S k) τ j
                · have hd' : (d : ℝ) < S k τ (Real.log (a₀ / μ)) :=
                    lt_of_lt_of_le ((Nat.cast_lt (α := ℝ)).2 hd) hf
                  rw [if_pos hd, if_pos hd']
                · rw [if_neg hd]
                  split_ifs <;> norm_num
              · push_neg at hp
                rw [ConvexMeasureNs1634.convex_measure_eq_zero_lem_214 E _ τ d hp]
                exact (h_abs_le_hyp_240 k τ d μ).1
            have hA := h_abs_le_hyp_240 k τ d μ
            have hB := h_mem_hyp_3832 k τ d μ
            set A := (IsLogLtPred4 a₀ (S k τ) d μ : ℝ)
            set B := (E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ : ℝ)
            nlinarith [mul_nonneg (sub_nonneg.2 hBA) (show (0 : ℝ) ≤ 1 - (A - B) by linarith [hA.2, hB.1])]
          calc ∑ k, ∑ d ∈ Finset.range m,
                ((IsLogLtPred4 a₀ (S k τ) d μ : ℝ) - E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ) ^ 2
              ≤ ∑ k, ∑ d ∈ Finset.range m, (IsLogLtPred4 a₀ (S k τ) d μ : ℝ) :=
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun d _ => hle k d
            _ ≤ ∑ k, S k τ (Real.log (a₀ / μ)) := Finset.sum_le_sum fun k _ => by
                obtain ⟨M, hM⟩ := log_height_abs_le_lem k τ (Real.log (a₀ / μ))
                simp only [log_lt_lem_38 hμ0, hM]
                exact sum_le_lem_54 m M
            _ ≤ n := h_sum_hyp_90 τ _
        · rw [Set.indicator_apply, if_neg hmem, mul_zero]
          refine le_of_eq (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => ?_)
          have h_ne_zero_hyp_1368 : (IsLogLtPred4 a₀ (S k τ) d μ : ℝ) = 0 := by
            by_contra coeff_ne_zero_of_val_lem
            exact hmem (hAs k τ d μ coeff_ne_zero_of_val_lem)
          have hB0 : (E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ : ℝ) = 0 := by
            by_contra coeff_ne_zero_of_val_lem
            exact hmem (hBs k τ d μ coeff_ne_zero_of_val_lem)
          rw [h_ne_zero_hyp_1368, hB0]
          norm_num
    calc ∑ k, ∑ d ∈ Finset.range m,
          ((IsLogLtPred4 a₀ (S k τ) d μ : ℝ) - E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ) ^ 2 / μ
        = (∑ k, ∑ d ∈ Finset.range m,
            ((IsLogLtPred4 a₀ (S k τ) d μ : ℝ) - E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ) ^ 2) * μ⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => div_eq_mul_inv _ _
      _ ≤ ((n : ℝ) * (Set.Ioc E.g.β (E.expDef_24 E.CoreArithmeticNs2718)).indicator (1 : ℝ → ℝ) μ -
          ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610)).indicator
            (1 : ℝ → ℝ) μ) * μ⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 hμ0.le)
      _ = R τ μ := by
          simp only [hR]
          rw [sub_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun j _ => by ring
  have h_le_hyp_8840 : E.g.β ≤ E.expDef_24 E.CoreArithmeticNs2718 :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) hη.le))
  have hI1 : ∫ μ in Set.Ioi 0, (Set.Ioc E.g.β (E.expDef_24 E.CoreArithmeticNs2718)).indicator (1 : ℝ → ℝ) μ * 1 / μ =
      E.CoreArithmeticNs2718 * E.N₁ * E.g.η := by
    rw [log_integral_eq_lem_12 hβ h_le_hyp_8840]
    simp only [expDef_24]
    rw [mul_div_cancel_left₀ _ hβ.ne', Real.log_exp]
  have hI2 : ∀ j, ∫ μ in Set.Ioi 0, (Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610)).indicator
      (1 : ℝ → ℝ) μ * 1 / μ = E.artinGaloisDef_610 := by
    intro j
    rw [log_integral_eq_lem_12 (hpos j) (le_mul_of_one_le_right (hpos j).le (Real.one_le_exp h_eq_hyp_4)),
      mul_div_cancel_left₀ _ (hpos j).ne', Real.log_exp]
  have hint : ∀ τ, ∫ μ in Set.Ioi 0, R τ μ = n * (E.CoreArithmeticNs2718 * E.N₁ * E.g.η) - (good τ).card * (n * E.artinGaloisDef_610) := by
    intro τ
    simp only [hR]
    rw [integral_sub ((integrable_eq_lem_92 hβ).const_mul _)
      (integrable_finset_sum _ fun j _ => (integrable_eq_lem_92 (hpos j)).const_mul _),
      integral_finset_sum _ fun j _ => (integrable_eq_lem_92 (hpos j)).const_mul _]
    simp only [integral_const_mul, hI1, hI2, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ τ, (E.CoreArithmeticNs2718 : ℝ) ≤ (good τ).card + J := by
    intro τ
    set schemes_curves_prop_lem_1272 := (Finset.range E.CoreArithmeticNs2718).filter (fun j => ¬ ∀ v ∈ s τ,
      v < Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ∨ Real.log (a₀ / E.expDef_24 j) < v) with h_step_hyp_23802
    have hsub : Finset.range E.CoreArithmeticNs2718 ⊆ good τ ∪ schemes_curves_prop_lem_1272 := by
      intro j hj
      by_cases hP : ∀ v ∈ s τ, v < Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ∨
          Real.log (a₀ / E.expDef_24 j) < v
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, hP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, hP⟩)
    have h_card_le_hyp_394 : schemes_curves_prop_lem_1272.card ≤ J := by
      refine le_trans ?_ (hs τ)
      have hex : ∀ j ∈ schemes_curves_prop_lem_1272, ∃ v ∈ s τ, Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ≤ v ∧
          v ≤ Real.log (a₀ / E.expDef_24 j) := by
        intro j hj
        have hj' := (Finset.mem_filter.1 hj).2
        push_neg at hj'
        exact hj'
      refine Finset.card_le_card_of_injOn (fun j => if hj : ∃ v ∈ s τ,
          Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ≤ v ∧ v ≤ Real.log (a₀ / E.expDef_24 j)
        then hj.choose else 0) ?_ ?_
      · intro j hj
        have he := hex j (Finset.mem_coe.1 hj)
        simp only [dif_pos he]
        exact Finset.mem_coe.2 he.choose_spec.1
      · intro j hj j' hj' heq
        have he := hex j (Finset.mem_coe.1 hj)
        have matrix_linear_eq_zero_lem_1192 := hex j' (Finset.mem_coe.1 hj')
        simp only [dif_pos he, dif_pos matrix_linear_eq_zero_lem_1192] at heq
        have c1 := he.choose_spec.2
        have c2 := matrix_linear_eq_zero_lem_1192.choose_spec.2
        rw [← heq] at c2
        exact ConvexMeasureNs1634.convex_measure_eq_of_log_exp_lem E ha c1.1 c1.2 c2.1 c2.2
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h1
    have h2 : ((E.CoreArithmeticNs2718 : ℕ) : ℝ) ≤ ((good τ).card + schemes_curves_prop_lem_1272.card : ℕ) := by exact_mod_cast h1
    have h3 : (schemes_curves_prop_lem_1272.card : ℝ) ≤ J := by exact_mod_cast h_card_le_hyp_394
    push_cast at h2
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ∑ k, artinGaloisDef_168 m (fun τ => IsLogLtPred4 a₀ (S k τ)) (E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)))
      = ∑ k, ∑ τ, ∑ d ∈ Finset.range m, ∫ μ in Set.Ioi 0,
          ((IsLogLtPred4 a₀ (S k τ) d μ : ℝ) - E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ) ^ 2 / μ :=
        Finset.sum_congr rfl fun k _ => sum_integral_mem_of_integrable_lem_4 m _ _ (prop_fld_1970 k) (h_ne_zero_hyp_1932 k) (hab k)
    _ = ∑ τ, ∫ μ in Set.Ioi 0, ∑ k, ∑ d ∈ Finset.range m,
          ((IsLogLtPred4 a₀ (S k τ) d μ : ℝ) - E.IsSubmoduleIffPred (logExpDef_2 E a₀ (S k)) τ d μ) ^ 2 / μ := by
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun τ _ => ?_)
        symm
        rw [integral_finset_sum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finset_sum]
          exact fun d _ => h_diff_on_diff_hyp_6 k τ d
        · exact fun k _ => integrable_finset_sum _ fun d _ => h_diff_on_diff_hyp_6 k τ d
    _ ≤ ∑ τ : L ≃ₐ[ℚ] L, ∫ μ in Set.Ioi 0, R τ μ := Finset.sum_le_sum fun τ _ =>
        setIntegral_mono_on (integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun d _ => h_diff_on_diff_hyp_6 k τ d)
          (h_integrable_hyp_56 τ) measurableSet_Ioi (matrix_linear_exists_lem_288 τ)
    _ ≤ ∑ h_step_hyp_22570 : L ≃ₐ[ℚ] L, (n : ℝ) * (E.CoreArithmeticNs2718 * E.g.η + J * (E.artinGaloisDef_610 + 2 * E.g.η)) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [hint τ]
        have hL : E.artinGaloisDef_610 = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
        have hc := hcard τ
        have h1 : ((E.CoreArithmeticNs2718 : ℝ) - (good τ).card) * E.artinGaloisDef_610 ≤ J * E.artinGaloisDef_610 :=
          mul_le_mul_of_nonneg_right (by linarith) h_eq_hyp_4
        have h3 : (n : ℝ) * (E.CoreArithmeticNs2718 * E.N₁ * E.g.η) - (good τ).card * (n * E.artinGaloisDef_610) =
            n * (E.CoreArithmeticNs2718 * E.g.η) + n * (((E.CoreArithmeticNs2718 : ℝ) - (good τ).card) * E.artinGaloisDef_610) := by
          rw [hL]; ring
        nlinarith [mul_le_mul_of_nonneg_left h1 hn, mul_nonneg (mul_nonneg hn (Nat.cast_nonneg J)) hη.le]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ArtinDedekindLSeries.ConvexMeasureNs1634
