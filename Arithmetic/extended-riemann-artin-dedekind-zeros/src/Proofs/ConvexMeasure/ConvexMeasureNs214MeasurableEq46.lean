module

public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLePart2
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374.ConvexMeasureNs214

open MeasureTheory

namespace ConvexMeasureNs1668

theorem measurable_eq_lem_46 (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (coreArithmeticDef_2130 η ψ s) := by
  unfold coreArithmeticDef_2130
  refine Measurable.ite (measurableSet_Ici : MeasurableSet (Set.Ici ((s : ℝ) * η))) ?_
    measurable_const
  exact (measurable_from_nat (f := ψ)).comp
    (Nat.measurable_floor.comp ((measurable_id.sub_const ((s : ℝ) * η)).div_const η))

theorem convex_measure_le_lem_1462 {ψ : ℕ → ℝ} (h_ne_zero_hyp_1598 : ∀ k, 0 ≤ ψ k) (η : ℝ) (s : ℕ) (u : ℝ) :
    0 ≤ coreArithmeticDef_2130 η ψ s u := by
  unfold coreArithmeticDef_2130
  split_ifs
  · exact h_ne_zero_hyp_1598 _
  · exact le_rfl

end ConvexMeasureNs1668

theorem measurable_eq_zero_lem_12 {η β a Δ : ℝ} (hη : 0 < η) (h_le_hyp_5230 : η ≤ β) (h_le_hyp_4492 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (h_ne_zero_hyp_1598 : ∀ k, 0 ≤ ψ k)
    (h_step_hyp_59594 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    Measurable (expSumDef_4 η β a Δ ψ) ∧
      (∀ u, 0 ≤ expSumDef_4 η β a Δ ψ u ∧ expSumDef_4 η β a Δ ψ u ≤ sumDef_600 η β ψ) ∧
      (∀ u, u ∉ Set.Ico a (a + Δ) → expSumDef_4 η β a Δ ψ u = 0) := by
  refine ⟨?_, fun u => ⟨?_, ?_⟩, fun u hu => ?_⟩
  · unfold expSumDef_4
    exact (Real.measurable_exp.comp (measurable_id.div_const 2).neg).mul
      (Finset.measurable_sum _ fun s _ =>
        measurable_const.mul (ConvexMeasureNs1668.measurable_eq_lem_46 η ψ s))
  · unfold expSumDef_4
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun s _ =>
      mul_nonneg (Real.exp_pos _).le (ConvexMeasureNs1668.convex_measure_le_lem_1462 h_ne_zero_hyp_1598 η s u))
  · have h_abs_hyp_36 : ∀ s ∈ IsConvexMeasureLePred52 η β a Δ,
        Real.exp (-(u / 2)) * (Real.exp ((s : ℝ) * η / 2) * coreArithmeticDef_2130 η ψ s u) ≤
          if (s : ℝ) * η ≤ u then ψ (⌊u / η⌋₊ - s) else 0 := by
      intro s _
      unfold coreArithmeticDef_2130
      split_ifs with h
      · have hk : ⌊(u - (s : ℝ) * η) / η⌋₊ = ⌊u / η⌋₊ - s := by
          rw [sub_div, mul_div_cancel_right₀ _ hη.ne', Nat.floor_sub_natCast]
        rw [hk, ← mul_assoc, ← Real.exp_add]
        have he : Real.exp (-(u / 2) + (s : ℝ) * η / 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by linarith)
        exact mul_le_of_le_one_left (h_ne_zero_hyp_1598 _) he
      · simp
    calc expSumDef_4 η β a Δ ψ u
        = ∑ s ∈ IsConvexMeasureLePred52 η β a Δ,
            Real.exp (-(u / 2)) * (Real.exp ((s : ℝ) * η / 2) * coreArithmeticDef_2130 η ψ s u) := by
          unfold expSumDef_4
          rw [Finset.mul_sum]
      _ ≤ ∑ s ∈ IsConvexMeasureLePred52 η β a Δ, if (s : ℝ) * η ≤ u then ψ (⌊u / η⌋₊ - s) else 0 :=
          Finset.sum_le_sum h_abs_hyp_36
      _ = ∑ s ∈ (IsConvexMeasureLePred52 η β a Δ).filter (fun s : ℕ => (s : ℝ) * η ≤ u), ψ (⌊u / η⌋₊ - s) :=
          (Finset.sum_filter _ _).symm
      _ = ∑ k ∈ ((IsConvexMeasureLePred52 η β a Δ).filter (fun s : ℕ => (s : ℝ) * η ≤ u)).image
            (fun s : ℕ => ⌊u / η⌋₊ - s), ψ k := by
          rw [Finset.sum_image]
          intro x hx y hy hxy
          have hx' := (Finset.mem_filter.1 hx).2
          have hy' := (Finset.mem_filter.1 hy).2
          have hxn : x ≤ ⌊u / η⌋₊ := Nat.le_floor ((le_div_iff₀ hη).2 hx')
          have h_step_hyp_18182 : y ≤ ⌊u / η⌋₊ := Nat.le_floor ((le_div_iff₀ hη).2 hy')
          simp only at hxy
          omega
      _ ≤ sumDef_600 η β ψ := by
          unfold sumDef_600
          rw [← Finset.sum_filter_of_ne (p := fun k => k < ⌊β / η⌋₊ + 1) ?_]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => h_ne_zero_hyp_1598 k
            intro k hk
            exact Finset.mem_range.2 (Finset.mem_filter.1 hk).2
          · intro k _ hk
            by_contra hlt
            apply hk
            apply h_step_hyp_59594
            have h1 : β / η < k := lt_of_lt_of_le (Nat.lt_floor_add_one _)
              (by exact_mod_cast not_lt.1 hlt)
            have h2 : β < k * η := (div_lt_iff₀ hη).1 h1
            nlinarith
  · unfold expSumDef_4
    rw [Finset.sum_eq_zero, mul_zero]
    intro s hs
    simp only [IsConvexMeasureLePred52, Finset.mem_filter] at hs
    obtain ⟨-, hs1, det_eq_lem_132⟩ := hs
    rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hu
    unfold coreArithmeticDef_2130
    split_ifs with h
    · rcases hu with hu | hu
      · linarith
      · have hfl := Nat.lt_floor_add_one ((u - (s : ℝ) * η) / η)
        have h3 : u - (s : ℝ) * η < ((⌊(u - (s : ℝ) * η) / η⌋₊ : ℝ) + 1) * η :=
          (div_lt_iff₀ hη).1 hfl
        rw [h_step_hyp_59594 _ (by linarith), mul_zero]
    · rw [mul_zero]

end ArtinDedekindLSeries.ConvexMeasureNs374.ConvexMeasureNs214
