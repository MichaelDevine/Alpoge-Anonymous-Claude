module

public import Proofs.MatrixLinear.CombinatoricsGraphNs618WittSubspace454

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

theorem exp_le_lem_84 (g : CoreArithmeticNs2422) {i i' : ℕ} (h : i ≤ i') :
    g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.val_fld_6058.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) g.val_fld_5168.le

theorem disjoint_abs_eq_lem (g : CoreArithmeticNs2422) {i i' : ℕ} (h : i ≠ i') : Disjoint (g.absDef_114 i) (g.absDef_114 i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hμ hμ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have e := exp_le_lem_84 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := exp_le_lem_84 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem convex_measure_lt_lem_264 {g : CoreArithmeticNs2422} (s : WittSubspaceNs8 g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.absDef_114 i) (m : ℕ) :
    s.convex_measure_eq_lem_2594 m μ = if m < s.f i then s.φ i else 0 := by
  unfold WittSubspaceNs8.convex_measure_eq_lem_2594
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_apply, hμ]
  · intro i' _ coeff_ne_zero_of_val_lem
    have hn : μ ∉ g.absDef_114 i' := fun h' => Set.disjoint_left.1 (disjoint_abs_eq_lem g coeff_ne_zero_of_val_lem) h' hμ
    simp [Set.indicator_apply, hn]
  · intro h
    exact absurd (Finset.mem_range.2 hi) h

theorem convex_measure_eq_zero_lem_210 {g : CoreArithmeticNs2422} (s : WittSubspaceNs8 g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.absDef_114 i) (m : ℕ) :
    s.convex_measure_eq_lem_2594 m μ = 0 := by
  unfold WittSubspaceNs8.convex_measure_eq_lem_2594
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Set.indicator_apply, hμ i (Finset.mem_range.1 hi)]

theorem convex_measure_exists_lem_256 {g : CoreArithmeticNs2422} (s : WittSubspaceNs8 g) (m : ℕ) (μ : ℝ) : s.convex_measure_eq_lem_2594 m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [convex_measure_lt_lem_264 s hi hμ]
    split_ifs
    · exact s.prop_fld_1072 i
    · exact zero_le_one
  · push_neg at h
    rw [convex_measure_eq_zero_lem_210 s h]
    exact zero_le_one

theorem measurable_sum_lt_lem {g : CoreArithmeticNs2422} (s : WittSubspaceNs8 g) {n : ℕ} (hf : ∀ i, s.f i ≤ n) : ConvexMeasureNs1910 n s.convex_measure_eq_lem_2594 := by
  refine ⟨fun m => ?_, ⟨1, convex_measure_exists_lem_256 s⟩, fun m μ => ?_, fun m hm => ?_⟩
  · change Measurable fun μ => ∑ i ∈ Finset.range g.K,
      (if m < s.f i then s.φ i * (g.absDef_114 i).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : m < s.f i
    · simp only [h, if_true]
      exact (measurable_one.indicator (by unfold CoreArithmeticNs2422.absDef_114; exact measurableSet_Ioc)).const_mul _
    · simp only [h, if_false]
      exact measurable_const
  · unfold WittSubspaceNs8.convex_measure_eq_lem_2594
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_rfl
  · funext μ
    simp only [WittSubspaceNs8.convex_measure_eq_lem_2594, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hn : ¬ m < s.f i := by have := hf i; omega
    simp [hn]

theorem convex_measure_le_lem_2290 {g : CoreArithmeticNs2422} (s : WittSubspaceNs8 g) : g.CoreArithmeticNs2604 s.convex_measure_eq_lem_2594 := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => convex_measure_eq_zero_lem_210 s hμ m⟩
  rw [convex_measure_lt_lem_264 s hi hμ, convex_measure_lt_lem_264 s hi hμ']

theorem convex_measure_le_lem_2464 {m a b : ℕ} (h : a ≤ b) :
    (if m < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 h) h2
  · exact zero_le_one
  · exact le_rfl

theorem convex_measure_le_lem_1182 {m a b : ℕ} (h : a ≤ b + 1) :
    (if m + 1 < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (by omega) h2
  · exact zero_le_one
  · exact le_rfl

theorem artin_galois_eq_of_galois_lem_2 (h : IsExpGaloisExistsPred) : IsPrimeCardExistsPred2 := by
  obtain ⟨c, hc⟩ := wittSubspaceDef_454 h
  refine ⟨c, ?_⟩
  intro w sc g hR q₀ hq₀ σ₀ σ₁ _ _ _ _ j hcard S hφ hf l L core_arithmetic_prop_lem_2620 hout hL N _ h_step_hyp_47426 h_step_hyp_44734 _ _ _ _ X T₀ T₁ h_mem_hyp_3464 h_exp_card_le_hyp_4
    h_lt_hyp_20 AlgebraicNumbers _ U hU hU₀ hU₁ hQb hE hN hN' u u' h_step_hyp_24928 hu hu' V₀ V₀' h_step_hyp_53970 h_step_hyp_17568 hp hp' x x' hx hx'
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_6406 : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.2.2.1
  have h_lin_indep_not_hyp : ∀ i, (S (some (.inr j))).f i ≤ (S none).f i ∧ (S none).f i ≤ (S (some (.inr j))).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + L
    · rw [core_arithmetic_prop_lem_2620 i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have h_exp_hyp_76 : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) :=
    exp_le_lem_84 g (by omega)
  have hhi : g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := exp_le_lem_84 g (show min (l + L) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have matrix_linear_eq_lem_9940 : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have h_eq_hyp_4880 : g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      q₀ * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + L) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + L := by
      exact_mod_cast (show min (l + L) g.K ≤ min l g.K + L by omega)
    linarith
  have h_exists_hyp_82 : ∀ m μ, (S (some (.inr j))).convex_measure_eq_lem_2594 m μ ≤ (S none).convex_measure_eq_lem_2594 m μ ∧
      (S none).convex_measure_eq_lem_2594 (m + 1) μ ≤ (S (some (.inr j))).convex_measure_eq_lem_2594 m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.absDef_114 i
    · obtain ⟨i, hi, h_step_hyp_31552⟩ := hμ
      have key : ∀ (s : WittSubspaceNs8 g) (m : ℕ), s.convex_measure_eq_lem_2594 m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => convex_measure_lt_lem_264 s hi h_step_hyp_31552 m
      simp only [key, hφ]
      exact ⟨convex_measure_le_lem_2464 (h_lin_indep_not_hyp i).1, convex_measure_le_lem_1182 (h_lin_indep_not_hyp i).2⟩
    · push_neg at hμ
      simp only [convex_measure_eq_zero_lem_210 _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((S none).convex_measure_eq_lem_2594 m μ : ℝ) - (S (some (.inr j))).convex_measure_eq_lem_2594 m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((S none).convex_measure_eq_lem_2594 m μ : ℝ) - (S (some (.inr j))).convex_measure_eq_lem_2594 m μ) ∧
        g.β * (((S none).convex_measure_eq_lem_2594 m μ : ℝ) - (S (some (.inr j))).convex_measure_eq_lem_2594 m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.absDef_114 i
    · obtain ⟨i, hi, h_step_hyp_31552⟩ := hμ
      have key : ∀ (s : WittSubspaceNs8 g) (m : ℕ), s.convex_measure_eq_lem_2594 m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => convex_measure_lt_lem_264 s hi h_step_hyp_31552 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + L
      · have hfi := core_arithmetic_prop_lem_2620 i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (S (some (.inr j))).f i := by
          by_contra coeff_ne_zero_of_val_lem
          rcases Nat.lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h1 | h1
          · simp [h1, show m < (S (some (.inr j))).f i + 1 by omega] at hd
          · simp [show ¬ m < (S (some (.inr j))).f i + 1 by omega, show ¬ m < (S (some (.inr j))).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((S (some (.inr j))).f i)), if_neg (lt_irrefl ((S (some (.inr j))).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := h_step_hyp_31552.1
        have h_le_hyp_15306 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_step_hyp_31552.2
        have e1 := exp_le_lem_84 g (show min l g.K ≤ i by omega)
        have e2 := exp_le_lem_84 g (show i + 1 ≤ min (l + L) g.K by omega)
        rw [Nat.cast_succ] at e2
        have matrix_linear_eq_lem_9940 : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le val_fld_6406, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [convex_measure_eq_zero_lem_210 _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  exact hc w sc g hR q₀ hq₀ σ₀ σ₁ j hcard (fun α => (S α).convex_measure_eq_lem_2594) (fun α => measurable_sum_lt_lem (S α) (hf α))
    (fun α => convex_measure_le_lem_2290 (S α)) (fun α => convex_measure_exists_lem_256 (S α)) g.β _ _ le_rfl
    (le_mul_of_one_le_right hβ.le val_fld_6406) hlo h_exp_hyp_76 hhi h_eq_hyp_4880 h_exists_hyp_82 hdiff N h_step_hyp_47426 h_step_hyp_44734 X T₀ T₁ h_mem_hyp_3464 h_exp_card_le_hyp_4 h_lt_hyp_20 AlgebraicNumbers U hU
    hU₀ hU₁ hQb hE hN hN' u u' h_step_hyp_24928 hu hu' V₀ V₀' h_step_hyp_53970 h_step_hyp_17568 hp hp' x x' hx hx'

end AnalyticZeroFree
