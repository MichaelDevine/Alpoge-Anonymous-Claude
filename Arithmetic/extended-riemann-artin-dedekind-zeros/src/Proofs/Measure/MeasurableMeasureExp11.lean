module

public import Proofs.Measure.MeasureIntegralComplex21
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace aux_sym_10207.AuxNs1330.AuxNs911

open MeasureTheory

namespace MeasurableMeasureNs99

theorem measurable_lem_32 (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (aux_sym_7892 η ψ s) := by
  unfold aux_sym_7892
  refine Measurable.ite (measurableSet_Ici : MeasurableSet (Set.Ici ((s : ℝ) * η))) ?_
    measurable_const
  exact (measurable_from_nat (f := ψ)).comp
    (Nat.measurable_floor.comp ((measurable_id.sub_const ((s : ℝ) * η)).div_const η))

theorem aux_le_lem_3623 {ψ : ℕ → ℝ} (h_step_43690 : ∀ k, 0 ≤ ψ k) (η : ℝ) (s : ℕ) (u : ℝ) :
    0 ≤ aux_sym_7892 η ψ s u := by
  unfold aux_sym_7892
  split_ifs
  · exact h_step_43690 _
  · exact le_rfl

end MeasurableMeasureNs99

theorem measurable_eq_zero_lem_2 {η β a Δ : ℝ} (hη : 0 < η) (h_step_18742 : η ≤ β) (h_step_16345 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (h_step_43690 : ∀ k, 0 ≤ ψ k)
    (h_step_52740 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    Measurable (expSumDef_5 η β a Δ ψ) ∧
      (∀ u, 0 ≤ expSumDef_5 η β a Δ ψ u ∧ expSumDef_5 η β a Δ ψ u ≤ finsetSumDef_143 η β ψ) ∧
      (∀ u, u ∉ Set.Ico a (a + Δ) → expSumDef_5 η β a Δ ψ u = 0) := by
  refine ⟨?_, fun u => ⟨?_, ?_⟩, fun u hu => ?_⟩
  · unfold expSumDef_5
    exact (Real.measurable_exp.comp (measurable_id.div_const 2).neg).mul
      (Finset.measurable_sum _ fun s _ =>
        measurable_const.mul (MeasurableMeasureNs99.measurable_lem_32 η ψ s))
  · unfold expSumDef_5
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun s _ =>
      mul_nonneg (Real.exp_pos _).le (MeasurableMeasureNs99.aux_le_lem_3623 h_step_43690 η s u))
  · have h_step_12338 : ∀ s ∈ finsetDef_172 η β a Δ,
        Real.exp (-(u / 2)) * (Real.exp ((s : ℝ) * η / 2) * aux_sym_7892 η ψ s u) ≤
          if (s : ℝ) * η ≤ u then ψ (⌊u / η⌋₊ - s) else 0 := by
      intro s _
      unfold aux_sym_7892
      split_ifs with h
      · have hk : ⌊(u - (s : ℝ) * η) / η⌋₊ = ⌊u / η⌋₊ - s := by
          rw [sub_div, mul_div_cancel_right₀ _ hη.ne', Nat.floor_sub_natCast]
        rw [hk, ← mul_assoc, ← Real.exp_add]
        have he : Real.exp (-(u / 2) + (s : ℝ) * η / 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by linarith)
        exact mul_le_of_le_one_left (h_step_43690 _) he
      · simp
    calc expSumDef_5 η β a Δ ψ u
        = ∑ s ∈ finsetDef_172 η β a Δ,
            Real.exp (-(u / 2)) * (Real.exp ((s : ℝ) * η / 2) * aux_sym_7892 η ψ s u) := by
          unfold expSumDef_5
          rw [Finset.mul_sum]
      _ ≤ ∑ s ∈ finsetDef_172 η β a Δ, if (s : ℝ) * η ≤ u then ψ (⌊u / η⌋₊ - s) else 0 :=
          Finset.sum_le_sum h_step_12338
      _ = ∑ s ∈ (finsetDef_172 η β a Δ).filter (fun s : ℕ => (s : ℝ) * η ≤ u), ψ (⌊u / η⌋₊ - s) :=
          (Finset.sum_filter _ _).symm
      _ = ∑ k ∈ ((finsetDef_172 η β a Δ).filter (fun s : ℕ => (s : ℝ) * η ≤ u)).image
            (fun s : ℕ => ⌊u / η⌋₊ - s), ψ k := by
          rw [Finset.sum_image]
          intro x hx y hy hxy
          have hx' := (Finset.mem_filter.1 hx).2
          have hy' := (Finset.mem_filter.1 hy).2
          have hxn : x ≤ ⌊u / η⌋₊ := Nat.le_floor ((le_div_iff₀ hη).2 hx')
          have h_step_16070 : y ≤ ⌊u / η⌋₊ := Nat.le_floor ((le_div_iff₀ hη).2 hy')
          simp only at hxy
          omega
      _ ≤ finsetSumDef_143 η β ψ := by
          unfold finsetSumDef_143
          rw [← Finset.sum_filter_of_ne (p := fun k => k < ⌊β / η⌋₊ + 1) ?_]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => h_step_43690 k
            intro k hk
            exact Finset.mem_range.2 (Finset.mem_filter.1 hk).2
          · intro k _ hk
            by_contra hlt
            apply hk
            apply h_step_52740
            have h1 : β / η < k := lt_of_lt_of_le (Nat.lt_floor_add_one _)
              (by exact_mod_cast not_lt.1 hlt)
            have h2 : β < k * η := (div_lt_iff₀ hη).1 h1
            nlinarith
  · unfold expSumDef_5
    rw [Finset.sum_eq_zero, mul_zero]
    intro s hs
    simp only [finsetDef_172, Finset.mem_filter] at hs
    obtain ⟨-, hs1, aux_sym_4074⟩ := hs
    rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hu
    unfold aux_sym_7892
    split_ifs with h
    · rcases hu with hu | hu
      · linarith
      · have hfl := Nat.lt_floor_add_one ((u - (s : ℝ) * η) / η)
        have h3 : u - (s : ℝ) * η < ((⌊(u - (s : ℝ) * η) / η⌋₊ : ℝ) + 1) * η :=
          (div_lt_iff₀ hη).1 hfl
        rw [h_step_52740 _ (by linarith), mul_zero]
    · rw [mul_zero]

end aux_sym_10207.AuxNs1330.AuxNs911
