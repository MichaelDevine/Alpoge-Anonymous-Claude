module

public import Proofs.Measure.MeasurableMeasureIntegrable76
public import Proofs.Measure.MeasurableMeasureIntegrableEq44

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace aux_sym_10207.AuxNs5117

open AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_7963 (E : AuxNs3964 L) {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (ha : 0 < a₀) (hnn : ∀ k τ u, 0 ≤ S k τ u) (aux_sym_1276 : ∀ k τ u, ∃ m : ℕ, S k τ u = m)
    (h_step_18220 : ∀ τ u, ∑ k, S k τ u ≤ n)
    (hsupp : ∀ k τ u, S k τ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.expDef_32 (E.aux_sym_7328 - E.m₁))
    (h_step_28062 : ∀ τ, ∃ s : Finset ℝ, s.card ≤ J ∧
      ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u')
    (m : ℕ) :
    ∑ k, auxDef_1180 m (fun τ => logNnrealDef_5 a₀ (S k τ)) (E.aux_sym_205 (algHomLogDef E a₀ (S k))) ≤
      Fintype.card (L ≃ₐ[ℚ] L) * n * (E.aux_sym_7328 * E.g.η + J * (E.auxDef_5233 + 2 * E.g.η)) := by
  classical
  choose s hs aux_sym_8090 using h_step_28062
  have hβ := E.g.fld_2271
  have hη := E.g.fld_2681
  have h_step_64 : 0 ≤ E.auxDef_5233 := mul_nonneg (by
    have : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.fld_1473
    linarith) hη.le
  have hpos : ∀ j, 0 < E.expDef_32 j := fun j => mul_pos hβ (Real.exp_pos _)
  have hAs : ∀ k τ d μ, (logNnrealDef_5 a₀ (S k τ) d μ : ℝ) ≠ 0 → E.g.β < μ ∧ μ ≤ E.expDef_32 E.aux_sym_7328 := by
    intro k τ d μ aux_sym_8036
    have hμ : 0 < μ := by
      by_contra hle
      apply aux_sym_8036
      unfold logNnrealDef_5
      rw [if_neg (fun h' => hle h'.1)]
      simp
    rw [log_lt_lem_19 hμ] at aux_sym_8036
    have hS : S k τ (Real.log (a₀ / μ)) ≠ 0 := by
      intro h0
      apply aux_sym_8036
      rw [h0, if_neg (not_lt.2 (Nat.cast_nonneg d))]
    obtain ⟨h1, h2⟩ := hsupp k τ _ hS
    have h_step_23756 : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
      field_simp
    rw [h_step_23756] at h1 h2
    exact ⟨h1, h2.trans (AuxNs5117.aux_le_lem_9182 E (Nat.sub_le _ _))⟩
  have hBs : ∀ k τ d μ, (E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ : ℝ) ≠ 0 → E.g.β < μ ∧ μ ≤ E.expDef_32 E.aux_sym_7328 := by
    intro k τ d μ aux_sym_8036
    by_cases hμ : ∃ j < E.aux_sym_7328, μ ∈ E.aux_sym_3794 j
    · obtain ⟨j, hj, h_step_14393⟩ := hμ
      exact AuxNs5117.aux_subset_lem_60 E hj h_step_14393
    · push_neg at hμ
      exact absurd (AuxNs5117.eq_zero_of_alg_hom_lem_15 E _ τ d hμ) aux_sym_8036
  have h_step_52969 : ∀ k τ d μ, 0 ≤ (logNnrealDef_5 a₀ (S k τ) d μ : ℝ) ∧ (logNnrealDef_5 a₀ (S k τ) d μ : ℝ) ≤ 1 := by
    intro k τ d μ
    unfold logNnrealDef_5
    split_ifs <;> simp
  have h_step_49132 : ∀ k τ d μ, 0 ≤ (E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ : ℝ) ∧
      (E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ : ℝ) ≤ 1 := by
    intro k τ d μ
    by_cases hμ : ∃ j < E.aux_sym_7328, μ ∈ E.aux_sym_3794 j
    · obtain ⟨j, hj, h_step_14393⟩ := hμ
      rw [AuxNs5117.lt_of_alg_hom_lem_22 E _ τ d hj h_step_14393]
      split_ifs <;> norm_num
    · push_neg at hμ
      rw [AuxNs5117.eq_zero_of_alg_hom_lem_15 E _ τ d hμ]
      norm_num
  have habs : ∀ x : ℝ, 0 ≤ x ∧ x ≤ 1 → |x| ≤ 1 := fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2
  have h_step_5902 : ∀ k τ d, AEStronglyMeasurable (fun μ => (logNnrealDef_5 a₀ (S k τ) d μ : ℝ))
      (volume.restrict (Set.Ioi 0)) := by
    intro k τ d
    refine (measurable_measure_of_finset_lem (b := 0) ha (aux_sym_8090 τ k)
      (fun x => if (d : ℝ) < x then (1 : ℝ) else 0)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
    simp only [sub_zero]
    rw [log_lt_lem_19 hμ]
  have aux_sym_6184 : ∀ k τ d, AEStronglyMeasurable (fun μ => (E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ : ℝ))
      (volume.restrict (Set.Ioi 0)) := by
    intro k τ d
    refine (Measurable.coe_nnreal_real ?_).aestronglyMeasurable
    show Measurable fun μ => ∑ j ∈ Finset.range E.aux_sym_7328,
      (if d < algHomLogDef E a₀ (S k) τ j then (E.aux_sym_3794 j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hd : d < algHomLogDef E a₀ (S k) τ j
    · simp only [hd, if_true]
      exact measurable_one.indicator (AuxNs5117.measurable_lem_29 E j)
    · simp only [hd, if_false]
      exact measurable_const
  have aux_sym_9233 : ∀ k τ d, IntegrableOn (fun μ => (logNnrealDef_5 a₀ (S k τ) d μ : ℝ) * logNnrealDef_5 a₀ (S k τ) d μ / μ)
      (Set.Ioi 0) := fun k τ d => integrable_of_measurable_lem_7 hβ (h_step_5902 k τ d) (h_step_5902 k τ d)
        (fun μ => habs _ (h_step_52969 k τ d μ)) (fun μ => habs _ (h_step_52969 k τ d μ)) (hAs k τ d)
  have h_step_51704 : ∀ k τ d, IntegrableOn (fun μ => (E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ : ℝ) *
      E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ / μ) (Set.Ioi 0) := fun k τ d => integrable_of_measurable_lem_7 hβ (aux_sym_6184 k τ d)
        (aux_sym_6184 k τ d) (fun μ => habs _ (h_step_49132 k τ d μ)) (fun μ => habs _ (h_step_49132 k τ d μ)) (hBs k τ d)
  have hab : ∀ k τ d, IntegrableOn (fun μ => (logNnrealDef_5 a₀ (S k τ) d μ : ℝ) *
      E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ / μ) (Set.Ioi 0) := fun k τ d => integrable_of_measurable_lem_7 hβ (h_step_5902 k τ d)
        (aux_sym_6184 k τ d) (fun μ => habs _ (h_step_52969 k τ d μ)) (fun μ => habs _ (h_step_49132 k τ d μ)) (hAs k τ d)
  have h_step_12493 : ∀ k τ d, IntegrableOn (fun μ => ((logNnrealDef_5 a₀ (S k τ) d μ : ℝ) -
      E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ) ^ 2 / μ) (Set.Ioi 0) := by
    intro k τ d
    refine (((aux_sym_9233 k τ d).add (h_step_51704 k τ d)).sub ((hab k τ d).const_mul 2)).congr (ae_of_all _ fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  set good : (L ≃ₐ[ℚ] L) → Finset ℕ := fun τ => (Finset.range E.aux_sym_7328).filter (fun j =>
    ∀ v ∈ s τ, v < Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)) ∨ Real.log (a₀ / E.expDef_32 j) < v) with h_step_52168
  set R : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ μ =>
    (n : ℝ) * ((Set.Ioc E.g.β (E.expDef_32 E.aux_sym_7328)).indicator (1 : ℝ → ℝ) μ * 1 / μ) -
      ∑ j ∈ good τ, (n : ℝ) * ((Set.Ioc (E.expDef_32 j) (E.expDef_32 j * Real.exp E.auxDef_5233)).indicator
        (1 : ℝ → ℝ) μ * 1 / μ) with hR
  have h_step_21673 : ∀ τ, IntegrableOn (R τ) (Set.Ioi 0) := fun τ =>
    ((integrable_indicator_lem_3 hβ).const_mul _).sub
      (integrable_finset_sum _ fun j _ => (integrable_indicator_lem_3 (hpos j)).const_mul _)
  have aux_sym_2202 : ∀ τ, ∀ μ ∈ Set.Ioi (0 : ℝ), ∑ k, ∑ d ∈ Finset.range m,
      ((logNnrealDef_5 a₀ (S k τ) d μ : ℝ) - E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ) ^ 2 / μ ≤ R τ μ := by
    intro τ μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have key : ∑ k, ∑ d ∈ Finset.range m,
        ((logNnrealDef_5 a₀ (S k τ) d μ : ℝ) - E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ) ^ 2 ≤
        (n : ℝ) * (Set.Ioc E.g.β (E.expDef_32 E.aux_sym_7328)).indicator (1 : ℝ → ℝ) μ -
          ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.expDef_32 j) (E.expDef_32 j * Real.exp E.auxDef_5233)).indicator
            (1 : ℝ → ℝ) μ := by
      by_cases hg : ∃ j₀ ∈ good τ, μ ∈ E.aux_sym_3794 j₀
      · obtain ⟨j₀, aux_sym_1391, h_step_14393⟩ := hg
        have h_step_51746 : j₀ < E.aux_sym_7328 := Finset.mem_range.1 (Finset.mem_filter.1 aux_sym_1391).1
        have aux_sym_6589 := (Finset.mem_filter.1 aux_sym_1391).2
        have aux_sym_6647 : ∀ k d, ((logNnrealDef_5 a₀ (S k τ) d μ : ℝ) - E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ) = 0 := by
          intro k d
          rw [log_lt_lem_19 hμ0, AuxNs5117.lt_of_alg_hom_lem_22 E _ τ d h_step_51746 h_step_14393]
          have hc := log_eq_of_alg_hom_lem_2 (a₀ := a₀) (aux_sym_1276 k) h_step_14393 (AuxNs5117.log_eq_of_exp_finset_lem E ha (aux_sym_8090 τ k) aux_sym_6589 h_step_14393)
          rw [← hc]
          by_cases hd : d < algHomLogDef E a₀ (S k) τ j₀ <;> simp [hd]
        have hL : ∑ k, ∑ d ∈ Finset.range m,
            ((logNnrealDef_5 a₀ (S k τ) d μ : ℝ) - E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => by rw [aux_sym_6647 k d]; norm_num
        have hmem : μ ∈ Set.Ioc E.g.β (E.expDef_32 E.aux_sym_7328) := AuxNs5117.aux_subset_lem_60 E h_step_51746 h_step_14393
        have hsum : ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.expDef_32 j) (E.expDef_32 j * Real.exp E.auxDef_5233)).indicator
            (1 : ℝ → ℝ) μ = n := by
          rw [Finset.sum_eq_single j₀]
          · rw [← AuxNs5117.aux_eq_lem_14158 E, Set.indicator_of_mem h_step_14393, Pi.one_apply, mul_one]
          · intro j _ aux_sym_8036
            rw [← AuxNs5117.aux_eq_lem_14158 E, Set.indicator_apply,
              if_neg (fun h' => aux_sym_8036 (AuxNs5117.aux_eq_lem_2906 E h' h_step_14393)), mul_zero]
          · intro h'
            exact absurd aux_sym_1391 h'
        rw [hL, hsum, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, sub_self]
      · push_neg at hg
        have hsum : ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.expDef_32 j) (E.expDef_32 j * Real.exp E.auxDef_5233)).indicator
            (1 : ℝ → ℝ) μ = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [← AuxNs5117.aux_eq_lem_14158 E, Set.indicator_apply, if_neg (hg j hj), mul_zero]
        rw [hsum, sub_zero]
        by_cases hmem : μ ∈ Set.Ioc E.g.β (E.expDef_32 E.aux_sym_7328)
        · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          have hle : ∀ k d, ((logNnrealDef_5 a₀ (S k τ) d μ : ℝ) - E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ) ^ 2 ≤
              (logNnrealDef_5 a₀ (S k τ) d μ : ℝ) := by
            intro k d
            have hBA : (E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ : ℝ) ≤ logNnrealDef_5 a₀ (S k τ) d μ := by
              by_cases hp : ∃ j < E.aux_sym_7328, μ ∈ E.aux_sym_3794 j
              · obtain ⟨j, hj, h_step_14393⟩ := hp
                rw [AuxNs5117.lt_of_alg_hom_lem_22 E _ τ d hj h_step_14393, log_lt_lem_19 hμ0]
                have hf := log_le_of_alg_hom_lem_3 (a₀ := a₀) (hnn k) τ h_step_14393
                by_cases hd : d < algHomLogDef E a₀ (S k) τ j
                · have hd' : (d : ℝ) < S k τ (Real.log (a₀ / μ)) :=
                    lt_of_lt_of_le ((Nat.cast_lt (α := ℝ)).2 hd) hf
                  rw [if_pos hd, if_pos hd']
                · rw [if_neg hd]
                  split_ifs <;> norm_num
              · push_neg at hp
                rw [AuxNs5117.eq_zero_of_alg_hom_lem_15 E _ τ d hp]
                exact (h_step_52969 k τ d μ).1
            have hA := h_step_52969 k τ d μ
            have hB := h_step_49132 k τ d μ
            set A := (logNnrealDef_5 a₀ (S k τ) d μ : ℝ)
            set B := (E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ : ℝ)
            nlinarith [mul_nonneg (sub_nonneg.2 hBA) (show (0 : ℝ) ≤ 1 - (A - B) by linarith [hA.2, hB.1])]
          calc ∑ k, ∑ d ∈ Finset.range m,
                ((logNnrealDef_5 a₀ (S k τ) d μ : ℝ) - E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ) ^ 2
              ≤ ∑ k, ∑ d ∈ Finset.range m, (logNnrealDef_5 a₀ (S k τ) d μ : ℝ) :=
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun d _ => hle k d
            _ ≤ ∑ k, S k τ (Real.log (a₀ / μ)) := Finset.sum_le_sum fun k _ => by
                obtain ⟨M, hM⟩ := aux_sym_1276 k τ (Real.log (a₀ / μ))
                simp only [log_lt_lem_19 hμ0, hM]
                exact finset_sum_le_lem_4 m M
            _ ≤ n := h_step_18220 τ _
        · rw [Set.indicator_apply, if_neg hmem, mul_zero]
          refine le_of_eq (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => ?_)
          have h_step_37854 : (logNnrealDef_5 a₀ (S k τ) d μ : ℝ) = 0 := by
            by_contra aux_sym_8036
            exact hmem (hAs k τ d μ aux_sym_8036)
          have hB0 : (E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ : ℝ) = 0 := by
            by_contra aux_sym_8036
            exact hmem (hBs k τ d μ aux_sym_8036)
          rw [h_step_37854, hB0]
          norm_num
    calc ∑ k, ∑ d ∈ Finset.range m,
          ((logNnrealDef_5 a₀ (S k τ) d μ : ℝ) - E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ) ^ 2 / μ
        = (∑ k, ∑ d ∈ Finset.range m,
            ((logNnrealDef_5 a₀ (S k τ) d μ : ℝ) - E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ) ^ 2) * μ⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => div_eq_mul_inv _ _
      _ ≤ ((n : ℝ) * (Set.Ioc E.g.β (E.expDef_32 E.aux_sym_7328)).indicator (1 : ℝ → ℝ) μ -
          ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.expDef_32 j) (E.expDef_32 j * Real.exp E.auxDef_5233)).indicator
            (1 : ℝ → ℝ) μ) * μ⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 hμ0.le)
      _ = R τ μ := by
          simp only [hR]
          rw [sub_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun j _ => by ring
  have h_step_31630 : E.g.β ≤ E.expDef_32 E.aux_sym_7328 :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) hη.le))
  have hI1 : ∫ μ in Set.Ioi 0, (Set.Ioc E.g.β (E.expDef_32 E.aux_sym_7328)).indicator (1 : ℝ → ℝ) μ * 1 / μ =
      E.aux_sym_7328 * E.N₁ * E.g.η := by
    rw [integral_log_eq_lem_3 hβ h_step_31630]
    simp only [expDef_32]
    rw [mul_div_cancel_left₀ _ hβ.ne', Real.log_exp]
  have hI2 : ∀ j, ∫ μ in Set.Ioi 0, (Set.Ioc (E.expDef_32 j) (E.expDef_32 j * Real.exp E.auxDef_5233)).indicator
      (1 : ℝ → ℝ) μ * 1 / μ = E.auxDef_5233 := by
    intro j
    rw [integral_log_eq_lem_3 (hpos j) (le_mul_of_one_le_right (hpos j).le (Real.one_le_exp h_step_64)),
      mul_div_cancel_left₀ _ (hpos j).ne', Real.log_exp]
  have hint : ∀ τ, ∫ μ in Set.Ioi 0, R τ μ = n * (E.aux_sym_7328 * E.N₁ * E.g.η) - (good τ).card * (n * E.auxDef_5233) := by
    intro τ
    simp only [hR]
    rw [integral_sub ((integrable_indicator_lem_3 hβ).const_mul _)
      (integrable_finset_sum _ fun j _ => (integrable_indicator_lem_3 (hpos j)).const_mul _),
      integral_finset_sum _ fun j _ => (integrable_indicator_lem_3 (hpos j)).const_mul _]
    simp only [integral_const_mul, hI1, hI2, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ τ, (E.aux_sym_7328 : ℝ) ≤ (good τ).card + J := by
    intro τ
    set aux_sym_8494 := (Finset.range E.aux_sym_7328).filter (fun j => ¬ ∀ v ∈ s τ,
      v < Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)) ∨ Real.log (a₀ / E.expDef_32 j) < v) with h_step_21078
    have hsub : Finset.range E.aux_sym_7328 ⊆ good τ ∪ aux_sym_8494 := by
      intro j hj
      by_cases hP : ∀ v ∈ s τ, v < Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)) ∨
          Real.log (a₀ / E.expDef_32 j) < v
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, hP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, hP⟩)
    have h_step_52183 : aux_sym_8494.card ≤ J := by
      refine le_trans ?_ (hs τ)
      have hex : ∀ j ∈ aux_sym_8494, ∃ v ∈ s τ, Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)) ≤ v ∧
          v ≤ Real.log (a₀ / E.expDef_32 j) := by
        intro j hj
        have hj' := (Finset.mem_filter.1 hj).2
        push_neg at hj'
        exact hj'
      refine Finset.card_le_card_of_injOn (fun j => if hj : ∃ v ∈ s τ,
          Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)) ≤ v ∧ v ≤ Real.log (a₀ / E.expDef_32 j)
        then hj.choose else 0) ?_ ?_
      · intro j hj
        have he := hex j (Finset.mem_coe.1 hj)
        simp only [dif_pos he]
        exact Finset.mem_coe.2 he.choose_spec.1
      · intro j hj j' hj' heq
        have he := hex j (Finset.mem_coe.1 hj)
        have aux_sym_7719 := hex j' (Finset.mem_coe.1 hj')
        simp only [dif_pos he, dif_pos aux_sym_7719] at heq
        have c1 := he.choose_spec.2
        have c2 := aux_sym_7719.choose_spec.2
        rw [← heq] at c2
        exact AuxNs5117.eq_of_exp_log_lem E ha c1.1 c1.2 c2.1 c2.2
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h1
    have h2 : ((E.aux_sym_7328 : ℕ) : ℝ) ≤ ((good τ).card + aux_sym_8494.card : ℕ) := by exact_mod_cast h1
    have h3 : (aux_sym_8494.card : ℝ) ≤ J := by exact_mod_cast h_step_52183
    push_cast at h2
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ∑ k, auxDef_1180 m (fun τ => logNnrealDef_5 a₀ (S k τ)) (E.aux_sym_205 (algHomLogDef E a₀ (S k)))
      = ∑ k, ∑ τ, ∑ d ∈ Finset.range m, ∫ μ in Set.Ioi 0,
          ((logNnrealDef_5 a₀ (S k τ) d μ : ℝ) - E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ) ^ 2 / μ :=
        Finset.sum_congr rfl fun k _ => integral_finset_eq_of_integrable_lem m _ _ (aux_sym_9233 k) (h_step_51704 k) (hab k)
    _ = ∑ τ, ∫ μ in Set.Ioi 0, ∑ k, ∑ d ∈ Finset.range m,
          ((logNnrealDef_5 a₀ (S k τ) d μ : ℝ) - E.aux_sym_205 (algHomLogDef E a₀ (S k)) τ d μ) ^ 2 / μ := by
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun τ _ => ?_)
        symm
        rw [integral_finset_sum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finset_sum]
          exact fun d _ => h_step_12493 k τ d
        · exact fun k _ => integrable_finset_sum _ fun d _ => h_step_12493 k τ d
    _ ≤ ∑ τ : L ≃ₐ[ℚ] L, ∫ μ in Set.Ioi 0, R τ μ := Finset.sum_le_sum fun τ _ =>
        setIntegral_mono_on (integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun d _ => h_step_12493 k τ d)
          (h_step_21673 τ) measurableSet_Ioi (aux_sym_2202 τ)
    _ ≤ ∑ h_step_19962 : L ≃ₐ[ℚ] L, (n : ℝ) * (E.aux_sym_7328 * E.g.η + J * (E.auxDef_5233 + 2 * E.g.η)) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [hint τ]
        have hL : E.auxDef_5233 = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
        have hc := hcard τ
        have h1 : ((E.aux_sym_7328 : ℝ) - (good τ).card) * E.auxDef_5233 ≤ J * E.auxDef_5233 :=
          mul_le_mul_of_nonneg_right (by linarith) h_step_64
        have h3 : (n : ℝ) * (E.aux_sym_7328 * E.N₁ * E.g.η) - (good τ).card * (n * E.auxDef_5233) =
            n * (E.aux_sym_7328 * E.g.η) + n * (((E.aux_sym_7328 : ℝ) - (good τ).card) * E.auxDef_5233) := by
          rw [hL]; ring
        nlinarith [mul_le_mul_of_nonneg_left h1 hn, mul_nonneg (mul_nonneg hn (Nat.cast_nonneg J)) hη.le]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end aux_sym_10207.AuxNs5117
