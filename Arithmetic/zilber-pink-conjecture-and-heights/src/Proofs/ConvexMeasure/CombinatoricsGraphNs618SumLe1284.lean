module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart16
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureIffPart2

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

theorem sum_le_lem_1284 (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (h_not_hyp_46 : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂)) {μ : ℝ}
    (hμ : 0 < μ) :
    ∑ α ∈ Finset.range A, (absDef_2 A α (φ μ) - if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0) ≤
      (if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) := by
  refine le_trans (sum_le_lem_998 A (hx μ)) ?_
  have h0 : (0 : ℝ) ≤ if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0 := by split_ifs <;> norm_num
  have h_deriv_hyp_28 : (0 : ℝ) ≤ if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0 := by split_ifs <;> norm_num
  by_cases h : 0 < φ μ ∧ φ μ < 1
  · rw [if_pos h]
    rcases h_not_hyp_46 μ hμ h.1 h.2 with h1 | h1
    · rw [if_pos h1]; linarith
    · rw [if_pos (show P₂ ≤ μ ∧ μ ≤ Q₂ from h1)]; linarith
  · rw [if_neg h]; linarith

theorem convex_measure_le_lem_3656 (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (h_not_hyp_46 : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂)) {μ : ℝ}
    (hμ : 0 < μ) {α : ℕ} (hα : α < A) :
    absDef_2 A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0) ≤
      (if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) :=
  le_trans (Finset.single_le_sum (f := fun β => absDef_2 A β (φ μ) - if (β : ℝ) + 1 ≤ A * φ μ then 1 else 0)
    (fun β _ => sub_nonneg.2 (core_arithmetic_le_lem_4276 A β _)) (Finset.mem_range.2 hα)) (sum_le_lem_1284 hx h_not_hyp_46 hμ)

theorem convex_measure_lt_lem_40 (g : CoreArithmeticNs2422) {i t : ℕ} (core_arithmetic_le_of_exp_norm_lem : i ≤ t) (μ : ℝ) :
    ((g.sumDef_520 i t 0 μ : ℝ≥0) : ℝ) =
      if g.β * Real.exp (i * g.η) < μ ∧ μ ≤ g.β * Real.exp (t * g.η) then 1 else 0 := by
  rw [exp_eq_lem_96 g core_arithmetic_le_of_exp_norm_lem μ, Set.indicator_apply]
  simp only [Set.mem_Ioc]
  split_ifs <;> simp

theorem measurable_exp_mono_le_lem (g : CoreArithmeticNs2422) (i t : ℕ) :
    Measurable (fun μ => ((g.sumDef_520 i t 0 μ : ℝ≥0) : ℝ)) := by
  apply measurable_coe_nnreal_real.comp
  have e : g.sumDef_520 i t 0 = fun μ => ∑ k ∈ Finset.Ico i t, (g.absDef_114 k).indicator 1 μ := by
    funext μ
    simp [CoreArithmeticNs2422.sumDef_520]
  rw [e]
  exact Finset.measurable_sum _ (fun k _ => measurable_one.indicator (by unfold CoreArithmeticNs2422.absDef_114; exact measurableSet_Ioc))

theorem convex_measure_le_lem_3142 {a b P Q R S T U W X μ : ℝ} (hμ : 0 < μ)
    (h : a ≤ (if P ≤ μ ∧ μ ≤ Q then 1 else 0) + (if R ≤ μ ∧ μ ≤ S then 1 else 0) +
      (if T ≤ μ ∧ μ ≤ U then 1 else 0) + (if W ≤ μ ∧ μ ≤ X then 1 else 0)) (hb : b = a / μ) :
    b ≤ (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ + (Set.Icc R S).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc T U).indicator (fun μ : ℝ => 1 / μ) μ + (Set.Icc W X).indicator (fun μ : ℝ => 1 / μ) μ := by
  rw [convex_measure_eq_of_zmod_lem_208, convex_measure_eq_of_zmod_lem_208, convex_measure_eq_of_zmod_lem_208, convex_measure_eq_of_zmod_lem_208, ← add_div, ← add_div, ← add_div, hb]
  exact div_le_div_of_nonneg_right h hμ.le

theorem convex_measure_prop_of_measurable_exp_lem_2 (g : CoreArithmeticNs2422) (h_measurable_hyp_72 : Measurable φ) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (h_not_hyp_46 : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂))
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (h_le_hyp_11618 : P₁ ≤ Q₁) (h_le_hyp_7890 : P₂ ≤ Q₂) (u v : ℕ → ℝ) (iA artinGaloisDef_970 : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hu : ∀ α < A, 0 < u α) (core_arithmetic_eq_lem_15176 : ∀ α < A, 0 < v α)
    (hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η)
    (hV : ∀ α < A, v α ≤ g.β * Real.exp (artinGaloisDef_970 α * g.η) ∧ g.β * Real.exp (artinGaloisDef_970 α * g.η) < v α * Real.exp g.η)
    (core_arithmetic_le_of_exp_norm_lem : ∀ α < A, iA α ≤ artinGaloisDef_970 α) :
    ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi (0 : ℝ),
        (absDef_2 A α (φ μ) - ((g.sumDef_520 (iA α) (artinGaloisDef_970 α) 0 μ : ℝ≥0) : ℝ)) ^ 2 / μ ≤
      (Real.log Q₁ - Real.log P₁) + (Real.log Q₂ - Real.log P₂) + A * (2 * g.η) := by
  have matrix_linear_exists_lem_288 : ∀ α < A, ∀ μ, 0 < μ → (absDef_2 A α (φ μ) - ((g.sumDef_520 (iA α) (artinGaloisDef_970 α) 0 μ : ℝ≥0) : ℝ)) ^ 2 ≤
      (absDef_2 A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
        ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
          (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (artinGaloisDef_970 α * g.η) then 1 else 0)) := by
    intro α hα μ hμ
    rw [convex_measure_lt_lem_40 g (core_arithmetic_le_of_exp_norm_lem α hα) μ]
    have h1 := abs_le_lem_1794
      (S := if g.β * Real.exp (iA α * g.η) < μ ∧ μ ≤ g.β * Real.exp (artinGaloisDef_970 α * g.η) then (1 : ℝ) else 0)
      (convex_measure_eq_zero_lem_540 A α (φ μ)) (by split_ifs <;> simp) (by split_ifs <;> simp) (core_arithmetic_le_lem_4276 A α (φ μ))
    have h2 := abs_le_lem_930 (hU α hα).1 (hV α hα).1 (hI α hα μ hμ) Iff.rfl
    linarith
  refine le_trans (convex_measure_prop_of_measurable_lem_88 measurableSet_Ioi
    (fun α μ => (absDef_2 A α (φ μ) - ((g.sumDef_520 (iA α) (artinGaloisDef_970 α) 0 μ : ℝ≥0) : ℝ)) ^ 2 / μ)
    (fun α => ((((cont_le_lem_10 A α).measurable.comp h_measurable_hyp_72).sub (measurable_exp_mono_le_lem g _ _)).pow_const 2).div
      measurable_id)
    u (fun α => g.β * Real.exp (iA α * g.η)) v (fun α => g.β * Real.exp (artinGaloisDef_970 α * g.η)) hP₁ hP₂ h_le_hyp_11618 h_le_hyp_7890
    (fun α hα => ⟨hu α hα, (hU α hα).1⟩) (fun α hα => ⟨core_arithmetic_eq_lem_15176 α hα, (hV α hα).1⟩)
    (fun α _ μ hμ => div_nonneg (sq_nonneg _) (le_of_lt hμ)) ?_ ?_) ?_
  · intro α hα μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    refine convex_measure_le_lem_3142 hμ' ?_ rfl
    linarith [matrix_linear_exists_lem_288 α hα μ hμ', convex_measure_le_lem_3656 hx h_not_hyp_46 hμ' hα]
  · intro μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    calc ∑ α ∈ Finset.range A, (absDef_2 A α (φ μ) - ((g.sumDef_520 (iA α) (artinGaloisDef_970 α) 0 μ : ℝ≥0) : ℝ)) ^ 2 / μ
        ≤ ∑ α ∈ Finset.range A, ((absDef_2 A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (artinGaloisDef_970 α * g.η) then 1 else 0))) / μ :=
          Finset.sum_le_sum fun α hα =>
            div_le_div_of_nonneg_right (matrix_linear_exists_lem_288 α (Finset.mem_range.1 hα) μ hμ') hμ'.le
      _ = (∑ α ∈ Finset.range A, (absDef_2 A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (artinGaloisDef_970 α * g.η) then 1 else 0))) / μ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ ((if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (artinGaloisDef_970 α * g.η) then 1 else 0))) / μ :=
          div_le_div_of_nonneg_right (by linarith [sum_le_lem_1284 (A := A) hx h_not_hyp_46 hμ']) hμ'.le
      _ = _ := by
          rw [convex_measure_eq_of_zmod_lem_208, convex_measure_eq_of_zmod_lem_208, add_div, add_div, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun α _ => by rw [convex_measure_eq_of_zmod_lem_208, convex_measure_eq_of_zmod_lem_208, add_div]
  · have hs : ∑ α ∈ Finset.range A, ((Real.log (g.β * Real.exp (iA α * g.η)) - Real.log (u α)) +
        (Real.log (g.β * Real.exp (artinGaloisDef_970 α * g.η)) - Real.log (v α))) ≤ ∑ α ∈ Finset.range A, 2 * g.η :=
      Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_range.1 hα
        have h1 := log_abs_le_lem_136 (hu α hα') (by have := g.val_fld_5168; positivity) (hU α hα').2
        have h2 := log_abs_le_lem_136 (core_arithmetic_eq_lem_15176 α hα') (by have := g.val_fld_5168; positivity) (hV α hα').2
        linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith

theorem exp_sum_integral_le_lem_2 (g : CoreArithmeticNs2422) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1) (h0 : ∀ μ, μ ≤ 0 → φ μ = 0)
    {W : ℝ} (h_prod_ne_zero_hyp_6 : 0 ≤ W) (hW : ∀ μ, 0 < μ → 0 < φ μ → μ ≤ W) (u v : ℕ → ℝ) (artinGaloisDef_970 : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hV : ∀ α < A, v α ≤ g.β * Real.exp (artinGaloisDef_970 α * g.η)) :
    A * ∫ μ in Set.Ioi (0 : ℝ), φ μ ≤ ∑ α ∈ Finset.range A, g.β * Real.exp (artinGaloisDef_970 α * g.η) + W := by
  refine sum_integral_le_lem_12 φ (fun μ => (hx μ).1) (fun α => g.β * Real.exp (artinGaloisDef_970 α * g.η))
    (fun α _ => by have := g.val_fld_5168; positivity) h_prod_ne_zero_hyp_6 ?_
  intro μ
  by_cases hμ : 0 < μ
  · have hs := sum_le_lem_998 A (hx μ)
    rw [Finset.sum_sub_distrib] at hs
    have polynomial_rings_eq_lem_5442 := sum_mem_lem_1214 A (hx μ)
    have hb1 : ∑ α ∈ Finset.range A, (if (α : ℝ) + 1 ≤ A * φ μ then (1 : ℝ) else 0) ≤
        ∑ α ∈ Finset.range A,
          (Set.Icc 0 (g.β * Real.exp (artinGaloisDef_970 α * g.η))).indicator (fun _ : ℝ => (1 : ℝ)) μ :=
      Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_range.1 hα
        by_cases h1 : (α : ℝ) + 1 ≤ A * φ μ
        · have hmem : μ ∈ Set.Icc 0 (g.β * Real.exp (artinGaloisDef_970 α * g.η)) :=
            ⟨hμ.le, by linarith [hV α hα', ((hI α hα' μ hμ).1 h1).2]⟩
          simp only [if_pos h1, Set.indicator_of_mem hmem, le_refl]
        · rw [if_neg h1]
          exact exp_le_lem_242 _ μ
    have hb2 : (if 0 < φ μ ∧ φ μ < 1 then (1 : ℝ) else 0) ≤
        (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ := by
      by_cases h1 : 0 < φ μ ∧ φ μ < 1
      · have hmem : μ ∈ Set.Icc 0 W := ⟨hμ.le, hW μ hμ h1.1⟩
        simp only [if_pos h1, Set.indicator_of_mem hmem, le_refl]
      · rw [if_neg h1]
        exact exp_le_lem_242 _ μ
    linarith
  · rw [h0 μ (not_lt.1 hμ), mul_zero]
    exact add_nonneg (Finset.sum_nonneg fun α _ => exp_le_lem_242 _ μ) (exp_le_lem_242 _ μ)

end ConvexMeasureNs1694
end AnalyticZeroFree
