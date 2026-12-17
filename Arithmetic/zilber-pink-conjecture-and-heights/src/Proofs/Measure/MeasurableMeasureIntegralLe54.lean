module
public import Proofs.Measure.MeasurableMeasureIntegrableLe88
public import Proofs.Measure.MeasurableMeasureContinuousIff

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

theorem sum_le_lem_381 (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (h_step_11660 : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂)) {μ : ℝ}
    (hμ : 0 < μ) :
    ∑ α ∈ Finset.range A, (aux_decl_55 A α (φ μ) - if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0) ≤
      (if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) := by
  refine le_trans (finset_sum_le_lem_88 A (hx μ)) ?_
  have h0 : (0 : ℝ) ≤ if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0 := by split_ifs <;> norm_num
  have h_step_51736 : (0 : ℝ) ≤ if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0 := by split_ifs <;> norm_num
  by_cases h : 0 < φ μ ∧ φ μ < 1
  · rw [if_pos h]
    rcases h_step_11660 μ hμ h.1 h.2 with h1 | h1
    · rw [if_pos h1]; linarith
    · rw [if_pos (show P₂ ≤ μ ∧ μ ≤ Q₂ from h1)]; linarith
  · rw [if_neg h]; linarith

theorem aux_le_lem_8891 (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (h_step_11660 : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂)) {μ : ℝ}
    (hμ : 0 < μ) {α : ℕ} (hα : α < A) :
    aux_decl_55 A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0) ≤
      (if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) :=
  le_trans (Finset.single_le_sum (f := fun β => aux_decl_55 A β (φ μ) - if (β : ℝ) + 1 ≤ A * φ μ then 1 else 0)
    (fun β _ => sub_nonneg.2 (aux_le_lem_6601 A β _)) (Finset.mem_range.2 hα)) (sum_le_lem_381 hx h_step_11660 hμ)

theorem nnreal_lem_9 (g : aux_sym_6503) {i t : ℕ} (aux_sym_6565 : i ≤ t) (μ : ℝ) :
    ((g.nnrealFinsetIndicatorDef_9 i t 0 μ : ℝ≥0) : ℝ) =
      if g.β * Real.exp (i * g.η) < μ ∧ μ ≤ g.β * Real.exp (t * g.η) then 1 else 0 := by
  rw [exp_indicator_lem g aux_sym_6565 μ, Set.indicator_apply]
  simp only [Set.mem_Ioc]
  split_ifs <;> simp

theorem measurable_lem_25 (g : aux_sym_6503) (i t : ℕ) :
    Measurable (fun μ => ((g.nnrealFinsetIndicatorDef_9 i t 0 μ : ℝ≥0) : ℝ)) := by
  apply measurable_coe_nnreal_real.comp
  have e : g.nnrealFinsetIndicatorDef_9 i t 0 = fun μ => ∑ k ∈ Finset.Ico i t, (g.aux_sym_2084 k).indicator 1 μ := by
    funext μ
    simp [aux_sym_6503.nnrealFinsetIndicatorDef_9]
  rw [e]
  exact Finset.measurable_sum _ (fun k _ => measurable_one.indicator (by unfold aux_sym_6503.aux_sym_2084; exact measurableSet_Ioc))

theorem indicator_le_lem_8 {a b P Q R S T U W X μ : ℝ} (hμ : 0 < μ)
    (h : a ≤ (if P ≤ μ ∧ μ ≤ Q then 1 else 0) + (if R ≤ μ ∧ μ ≤ S then 1 else 0) +
      (if T ≤ μ ∧ μ ≤ U then 1 else 0) + (if W ≤ μ ∧ μ ≤ X then 1 else 0)) (hb : b = a / μ) :
    b ≤ (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ + (Set.Icc R S).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc T U).indicator (fun μ : ℝ => 1 / μ) μ + (Set.Icc W X).indicator (fun μ : ℝ => 1 / μ) μ := by
  rw [aux_lem_10606, aux_lem_10606, aux_lem_10606, aux_lem_10606, ← add_div, ← add_div, ← add_div, hb]
  exact div_le_div_of_nonneg_right h hμ.le

theorem integral_log_le_of_measurable_lem_2 (g : aux_sym_6503) (h_step_32964 : Measurable φ) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (h_step_11660 : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂))
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (h_step_41766 : P₁ ≤ Q₁) (h_step_28222 : P₂ ≤ Q₂) (u v : ℕ → ℝ) (iA aux_sym_6470 : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hu : ∀ α < A, 0 < u α) (aux_sym_6589 : ∀ α < A, 0 < v α)
    (hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η)
    (hV : ∀ α < A, v α ≤ g.β * Real.exp (aux_sym_6470 α * g.η) ∧ g.β * Real.exp (aux_sym_6470 α * g.η) < v α * Real.exp g.η)
    (aux_sym_6565 : ∀ α < A, iA α ≤ aux_sym_6470 α) :
    ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi (0 : ℝ),
        (aux_decl_55 A α (φ μ) - ((g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α) 0 μ : ℝ≥0) : ℝ)) ^ 2 / μ ≤
      (Real.log Q₁ - Real.log P₁) + (Real.log Q₂ - Real.log P₂) + A * (2 * g.η) := by
  have aux_sym_2202 : ∀ α < A, ∀ μ, 0 < μ → (aux_decl_55 A α (φ μ) - ((g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α) 0 μ : ℝ≥0) : ℝ)) ^ 2 ≤
      (aux_decl_55 A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
        ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
          (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (aux_sym_6470 α * g.η) then 1 else 0)) := by
    intro α hα μ hμ
    rw [nnreal_lem_9 g (aux_sym_6565 α hα) μ]
    have h1 := aux_le_lem_7842
      (S := if g.β * Real.exp (iA α * g.η) < μ ∧ μ ≤ g.β * Real.exp (aux_sym_6470 α * g.η) then (1 : ℝ) else 0)
      (aux_le_lem_4792 A α (φ μ)) (by split_ifs <;> simp) (by split_ifs <;> simp) (aux_le_lem_6601 A α (φ μ))
    have h2 := aux_le_lem_4150 (hU α hα).1 (hV α hα).1 (hI α hα μ hμ) Iff.rfl
    linarith
  refine le_trans (integral_log_le_of_measurable_lem_4 measurableSet_Ioi
    (fun α μ => (aux_decl_55 A α (φ μ) - ((g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α) 0 μ : ℝ≥0) : ℝ)) ^ 2 / μ)
    (fun α => ((((continuous_lem_146 A α).measurable.comp h_step_32964).sub (measurable_lem_25 g _ _)).pow_const 2).div
      measurable_id)
    u (fun α => g.β * Real.exp (iA α * g.η)) v (fun α => g.β * Real.exp (aux_sym_6470 α * g.η)) hP₁ hP₂ h_step_41766 h_step_28222
    (fun α hα => ⟨hu α hα, (hU α hα).1⟩) (fun α hα => ⟨aux_sym_6589 α hα, (hV α hα).1⟩)
    (fun α _ μ hμ => div_nonneg (sq_nonneg _) (le_of_lt hμ)) ?_ ?_) ?_
  · intro α hα μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    refine indicator_le_lem_8 hμ' ?_ rfl
    linarith [aux_sym_2202 α hα μ hμ', aux_le_lem_8891 hx h_step_11660 hμ' hα]
  · intro μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    calc ∑ α ∈ Finset.range A, (aux_decl_55 A α (φ μ) - ((g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α) 0 μ : ℝ≥0) : ℝ)) ^ 2 / μ
        ≤ ∑ α ∈ Finset.range A, ((aux_decl_55 A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (aux_sym_6470 α * g.η) then 1 else 0))) / μ :=
          Finset.sum_le_sum fun α hα =>
            div_le_div_of_nonneg_right (aux_sym_2202 α (Finset.mem_range.1 hα) μ hμ') hμ'.le
      _ = (∑ α ∈ Finset.range A, (aux_decl_55 A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (aux_sym_6470 α * g.η) then 1 else 0))) / μ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ ((if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (aux_sym_6470 α * g.η) then 1 else 0))) / μ :=
          div_le_div_of_nonneg_right (by linarith [sum_le_lem_381 (A := A) hx h_step_11660 hμ']) hμ'.le
      _ = _ := by
          rw [aux_lem_10606, aux_lem_10606, add_div, add_div, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun α _ => by rw [aux_lem_10606, aux_lem_10606, add_div]
  · have hs : ∑ α ∈ Finset.range A, ((Real.log (g.β * Real.exp (iA α * g.η)) - Real.log (u α)) +
        (Real.log (g.β * Real.exp (aux_sym_6470 α * g.η)) - Real.log (v α))) ≤ ∑ α ∈ Finset.range A, 2 * g.η :=
      Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_range.1 hα
        have h1 := log_le_lem_549 (hu α hα') (by have := g.fld_2271; positivity) (hU α hα').2
        have h2 := log_le_lem_549 (aux_sym_6589 α hα') (by have := g.fld_2271; positivity) (hV α hα').2
        linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith

theorem integral_exp_le_lem_11 (g : aux_sym_6503) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1) (h0 : ∀ μ, μ ≤ 0 → φ μ = 0)
    {W : ℝ} (h_step_30850 : 0 ≤ W) (hW : ∀ μ, 0 < μ → 0 < φ μ → μ ≤ W) (u v : ℕ → ℝ) (aux_sym_6470 : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hV : ∀ α < A, v α ≤ g.β * Real.exp (aux_sym_6470 α * g.η)) :
    A * ∫ μ in Set.Ioi (0 : ℝ), φ μ ≤ ∑ α ∈ Finset.range A, g.β * Real.exp (aux_sym_6470 α * g.η) + W := by
  refine integral_finset_le_of_indicator_lem φ (fun μ => (hx μ).1) (fun α => g.β * Real.exp (aux_sym_6470 α * g.η))
    (fun α _ => by have := g.fld_2271; positivity) h_step_30850 ?_
  intro μ
  by_cases hμ : 0 < μ
  · have hs := finset_sum_le_lem_88 A (hx μ)
    rw [Finset.sum_sub_distrib] at hs
    have aux_sym_8119 := finset_sum_eq_lem_96 A (hx μ)
    have hb1 : ∑ α ∈ Finset.range A, (if (α : ℝ) + 1 ≤ A * φ μ then (1 : ℝ) else 0) ≤
        ∑ α ∈ Finset.range A,
          (Set.Icc 0 (g.β * Real.exp (aux_sym_6470 α * g.η))).indicator (fun _ : ℝ => (1 : ℝ)) μ :=
      Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_range.1 hα
        by_cases h1 : (α : ℝ) + 1 ≤ A * φ μ
        · have hmem : μ ∈ Set.Icc 0 (g.β * Real.exp (aux_sym_6470 α * g.η)) :=
            ⟨hμ.le, by linarith [hV α hα', ((hI α hα' μ hμ).1 h1).2]⟩
          simp only [if_pos h1, Set.indicator_of_mem hmem, le_refl]
        · rw [if_neg h1]
          exact indicator_le_lem_4 _ μ
    have hb2 : (if 0 < φ μ ∧ φ μ < 1 then (1 : ℝ) else 0) ≤
        (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ := by
      by_cases h1 : 0 < φ μ ∧ φ μ < 1
      · have hmem : μ ∈ Set.Icc 0 W := ⟨hμ.le, hW μ hμ h1.1⟩
        simp only [if_pos h1, Set.indicator_of_mem hmem, le_refl]
      · rw [if_neg h1]
        exact indicator_le_lem_4 _ μ
    linarith
  · rw [h0 μ (not_lt.1 hμ), mul_zero]
    exact add_nonneg (Finset.sum_nonneg fun α _ => indicator_le_lem_4 _ μ) (indicator_le_lem_4 _ μ)

end AuxNs5281
end aux_sym_9833
