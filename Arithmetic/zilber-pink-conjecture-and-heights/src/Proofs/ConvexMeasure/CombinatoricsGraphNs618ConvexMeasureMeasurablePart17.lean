module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe1284

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal
noncomputable section
namespace AnalyticZeroFree
namespace ConvexMeasureNs1694

variable {A : ℕ} {φ : ℝ → ℝ} {P₁ Q₁ P₂ Q₂ : ℝ}

theorem convex_measure_prop_of_measurable_exp_lem (g : CoreArithmeticNs2422) {ψ : ℝ → ℝ} (h_measurable_hyp_84 : Measurable ψ) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (h_not_hyp_46 : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂))
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (h_le_hyp_11618 : P₁ ≤ Q₁) (h_le_hyp_7890 : P₂ ≤ Q₂) (u v : ℕ → ℝ) (iA : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hu : ∀ α < A, 0 < u α)
    (hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η)
    {j₀ : ℝ} (prop_fld_236 : 0 < j₀)
    (hsplit : ∀ μ, j₀ < μ → (ψ μ = 1 - φ μ ∧ ∀ α < A, μ < v α) ∨
      (ψ μ = 0 ∧ ∀ α < A, g.β * Real.exp (iA α * g.η) < μ)) :
    ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi j₀,
        (absDef_2 A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
      (Real.log Q₁ - Real.log P₁) + (Real.log Q₂ - Real.log P₂) + A * g.η := by
  have matrix_linear_exists_lem_288 : ∀ α < A, ∀ μ, j₀ < μ →
      (absDef_2 A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 ≤
        (absDef_2 A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0)) := by
    intro α hα μ hμ
    have hμ0 : 0 < μ := lt_trans prop_fld_236 hμ
    have h_step_hyp_41356 := sub_nonneg.2 (core_arithmetic_le_lem_4276 A α (φ μ))
    have prod_prop_lem : (0 : ℝ) ≤ if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0 := by
      split_ifs <;> norm_num
    have h_mem_hyp_784 : (0 : ℝ) ≤ if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0 := by split_ifs <;> norm_num
    rcases hsplit μ hμ with ⟨hψ, core_arithmetic_eq_lem_15176⟩ | ⟨hψ, h_eq_hyp_5566⟩
    · have hcomp := core_arithmetic_eq_lem_21354 hα (φ μ)
      rw [hψ, show absDef_2 A (A - 1 - α) (1 - φ μ) = 1 - absDef_2 A α (φ μ) by linarith]
      have h1 := abs_le_lem_1794 (S := if g.β * Real.exp (iA α * g.η) < μ ∧ μ ≤ v α then (1 : ℝ) else 0)
        (convex_measure_eq_zero_lem_540 A α (φ μ)) (by split_ifs <;> simp) (by split_ifs <;> simp)
        (core_arithmetic_le_lem_4276 A α (φ μ))
      have h2 := abs_le_lem_930 (hU α hα).1 (le_refl (v α)) (hI α hα μ hμ0) Iff.rfl
      have h3 : (if v α ≤ μ ∧ μ ≤ v α then (1 : ℝ) else 0) = 0 :=
        if_neg (fun h => by linarith [h.1, core_arithmetic_eq_lem_15176 α hα])
      have h4 : (1 - absDef_2 A α (φ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 =
          (absDef_2 A α (φ μ) - if g.β * Real.exp (iA α * g.η) < μ ∧ μ ≤ v α then 1 else 0) ^ 2 := by
        by_cases hμU : μ ≤ g.β * Real.exp (iA α * g.η)
        · rw [if_pos hμU, if_neg (fun h => by linarith [h.1])]
          ring
        · rw [if_neg hμU, if_pos ⟨lt_of_not_ge hμU, (core_arithmetic_eq_lem_15176 α hα).le⟩]
          ring
      rw [h4]
      linarith
    · rw [hψ, convex_measure_eq_zero_lem_556, if_neg (not_le.2 (h_eq_hyp_5566 α hα))]
      have h0 : ((0 : ℝ) - 0) ^ 2 = 0 := by norm_num
      rw [h0]
      linarith
  refine le_trans (convex_measure_prop_of_measurable_lem_88 measurableSet_Ioi
    (fun α μ => (absDef_2 A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ)
    (fun α => ((((cont_le_lem_10 A (A - 1 - α)).measurable.comp h_measurable_hyp_84).sub
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)).pow_const 2).div measurable_id)
    u (fun α => g.β * Real.exp (iA α * g.η)) (fun _ => 1) (fun _ => 1) hP₁ hP₂ h_le_hyp_11618 h_le_hyp_7890
    (fun α hα => ⟨hu α hα, (hU α hα).1⟩) (fun _ _ => ⟨one_pos, le_rfl⟩)
    (fun α _ μ hμ => div_nonneg (sq_nonneg _) (le_of_lt (lt_trans prop_fld_236 hμ))) ?_ ?_) ?_
  · intro α hα μ hμ
    have hμ' : (0 : ℝ) < μ := lt_trans prop_fld_236 hμ
    refine convex_measure_le_lem_3142 hμ' ?_ rfl
    linarith [matrix_linear_exists_lem_288 α hα μ hμ, convex_measure_le_lem_3656 hx h_not_hyp_46 hμ' hα]
  · intro μ hμ
    have hμ' : (0 : ℝ) < μ := lt_trans prop_fld_236 hμ
    calc ∑ α ∈ Finset.range A,
          (absDef_2 A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ
        ≤ ∑ α ∈ Finset.range A, ((absDef_2 A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ :=
          Finset.sum_le_sum fun α hα =>
            div_le_div_of_nonneg_right (matrix_linear_exists_lem_288 α (Finset.mem_range.1 hα) μ hμ) hμ'.le
      _ = (∑ α ∈ Finset.range A, (absDef_2 A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ ((if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ :=
          div_le_div_of_nonneg_right (by linarith [sum_le_lem_1284 (A := A) hx h_not_hyp_46 hμ']) hμ'.le
      _ = _ := by
          rw [convex_measure_eq_of_zmod_lem_208, convex_measure_eq_of_zmod_lem_208, add_div, add_div, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun α _ => by rw [convex_measure_eq_of_zmod_lem_208, convex_measure_eq_of_zmod_lem_208, add_div]
  · have hs : ∑ α ∈ Finset.range A, ((Real.log (g.β * Real.exp (iA α * g.η)) - Real.log (u α)) +
        (Real.log 1 - Real.log 1)) ≤ ∑ α ∈ Finset.range A, g.η :=
      Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_range.1 hα
        have h1 := log_abs_le_lem_136 (hu α hα') (by have := g.val_fld_5168; positivity) (hU α hα').2
        linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith

end ConvexMeasureNs1694
end AnalyticZeroFree
