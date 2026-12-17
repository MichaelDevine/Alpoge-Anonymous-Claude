module
public import Proofs.Measure.MeasurableMeasureIntegralLe54

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_9833
namespace AuxNs5281

variable {A : ℕ} {φ : ℝ → ℝ} {P₁ Q₁ P₂ Q₂ : ℝ}

theorem integral_exp_le_of_measurable_lem_2 (g : aux_sym_6503) {ψ : ℝ → ℝ} (h_step_38366 : Measurable ψ) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (h_step_11660 : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂))
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (h_step_41766 : P₁ ≤ Q₁) (h_step_28222 : P₂ ≤ Q₂) (u v : ℕ → ℝ) (iA : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hu : ∀ α < A, 0 < u α)
    (hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η)
    {j₀ : ℝ} (aux_sym_1391 : 0 < j₀)
    (hsplit : ∀ μ, j₀ < μ → (ψ μ = 1 - φ μ ∧ ∀ α < A, μ < v α) ∨
      (ψ μ = 0 ∧ ∀ α < A, g.β * Real.exp (iA α * g.η) < μ)) :
    ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi j₀,
        (aux_decl_55 A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
      (Real.log Q₁ - Real.log P₁) + (Real.log Q₂ - Real.log P₂) + A * g.η := by
  have aux_sym_2202 : ∀ α < A, ∀ μ, j₀ < μ →
      (aux_decl_55 A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 ≤
        (aux_decl_55 A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0)) := by
    intro α hα μ hμ
    have hμ0 : 0 < μ := lt_trans aux_sym_1391 hμ
    have h_step_36500 := sub_nonneg.2 (aux_le_lem_6601 A α (φ μ))
    have aux_sym_903 : (0 : ℝ) ≤ if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0 := by
      split_ifs <;> norm_num
    have h_step_9610 : (0 : ℝ) ≤ if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0 := by split_ifs <;> norm_num
    rcases hsplit μ hμ with ⟨hψ, aux_sym_6589⟩ | ⟨hψ, h_step_32040⟩
    · have hcomp := aux_eq_lem_13725 hα (φ μ)
      rw [hψ, show aux_decl_55 A (A - 1 - α) (1 - φ μ) = 1 - aux_decl_55 A α (φ μ) by linarith]
      have h1 := aux_le_lem_7842 (S := if g.β * Real.exp (iA α * g.η) < μ ∧ μ ≤ v α then (1 : ℝ) else 0)
        (aux_le_lem_4792 A α (φ μ)) (by split_ifs <;> simp) (by split_ifs <;> simp)
        (aux_le_lem_6601 A α (φ μ))
      have h2 := aux_le_lem_4150 (hU α hα).1 (le_refl (v α)) (hI α hα μ hμ0) Iff.rfl
      have h3 : (if v α ≤ μ ∧ μ ≤ v α then (1 : ℝ) else 0) = 0 :=
        if_neg (fun h => by linarith [h.1, aux_sym_6589 α hα])
      have h4 : (1 - aux_decl_55 A α (φ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 =
          (aux_decl_55 A α (φ μ) - if g.β * Real.exp (iA α * g.η) < μ ∧ μ ≤ v α then 1 else 0) ^ 2 := by
        by_cases hμU : μ ≤ g.β * Real.exp (iA α * g.η)
        · rw [if_pos hμU, if_neg (fun h => by linarith [h.1])]
          ring
        · rw [if_neg hμU, if_pos ⟨lt_of_not_ge hμU, (aux_sym_6589 α hα).le⟩]
          ring
      rw [h4]
      linarith
    · rw [hψ, aux_eq_zero_lem_1044, if_neg (not_le.2 (h_step_32040 α hα))]
      have h0 : ((0 : ℝ) - 0) ^ 2 = 0 := by norm_num
      rw [h0]
      linarith
  refine le_trans (integral_log_le_of_measurable_lem_4 measurableSet_Ioi
    (fun α μ => (aux_decl_55 A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ)
    (fun α => ((((continuous_lem_146 A (A - 1 - α)).measurable.comp h_step_38366).sub
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)).pow_const 2).div measurable_id)
    u (fun α => g.β * Real.exp (iA α * g.η)) (fun _ => 1) (fun _ => 1) hP₁ hP₂ h_step_41766 h_step_28222
    (fun α hα => ⟨hu α hα, (hU α hα).1⟩) (fun _ _ => ⟨one_pos, le_rfl⟩)
    (fun α _ μ hμ => div_nonneg (sq_nonneg _) (le_of_lt (lt_trans aux_sym_1391 hμ))) ?_ ?_) ?_
  · intro α hα μ hμ
    have hμ' : (0 : ℝ) < μ := lt_trans aux_sym_1391 hμ
    refine indicator_le_lem_8 hμ' ?_ rfl
    linarith [aux_sym_2202 α hα μ hμ, aux_le_lem_8891 hx h_step_11660 hμ' hα]
  · intro μ hμ
    have hμ' : (0 : ℝ) < μ := lt_trans aux_sym_1391 hμ
    calc ∑ α ∈ Finset.range A,
          (aux_decl_55 A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ
        ≤ ∑ α ∈ Finset.range A, ((aux_decl_55 A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ :=
          Finset.sum_le_sum fun α hα =>
            div_le_div_of_nonneg_right (aux_sym_2202 α (Finset.mem_range.1 hα) μ hμ) hμ'.le
      _ = (∑ α ∈ Finset.range A, (aux_decl_55 A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ ((if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ :=
          div_le_div_of_nonneg_right (by linarith [sum_le_lem_381 (A := A) hx h_step_11660 hμ']) hμ'.le
      _ = _ := by
          rw [aux_lem_10606, aux_lem_10606, add_div, add_div, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun α _ => by rw [aux_lem_10606, aux_lem_10606, add_div]
  · have hs : ∑ α ∈ Finset.range A, ((Real.log (g.β * Real.exp (iA α * g.η)) - Real.log (u α)) +
        (Real.log 1 - Real.log 1)) ≤ ∑ α ∈ Finset.range A, g.η :=
      Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_range.1 hα
        have h1 := log_le_lem_549 (hu α hα') (by have := g.fld_2271; positivity) (hU α hα').2
        linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith

end AuxNs5281
end aux_sym_9833
