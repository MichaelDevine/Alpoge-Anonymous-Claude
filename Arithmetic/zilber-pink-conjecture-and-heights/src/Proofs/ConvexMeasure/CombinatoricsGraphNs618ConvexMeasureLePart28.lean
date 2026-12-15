module
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpLe482
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureIffPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableEq150

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace ConvexMeasureNs1694

variable {e : ℝ → ℝ} {h₀ β' : ℝ}

theorem convex_measure_le_lem_1418 (hh : 0 < h₀) : (coreArithmeticDef_400 (1 / 20) h₀ : ℝ) * h₀ ≤ 1 / 20 + h₀ := by
  have h1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) hh.le)
  have h2 := mul_lt_mul_of_pos_right h1 hh
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h2
  unfold coreArithmeticDef_400
  linarith

theorem convex_measure_mem_lem_324 (he : ConvexMeasureNs466 (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (j₁ j₂ : ℤ)
    (μ : ℝ) : IsLogLtPred2 e (1 / 20) h₀ β' j₁ j₂ μ ∈ Set.Icc 0 1 := by
  unfold IsLogLtPred2
  split_ifs
  · exact convex_measure_mem_lem_334 he (by norm_num) (by norm_num) hh (by linarith) _ _ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem exp_iff_lem_24 (he : ConvexMeasureNs466 (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    {j₂ j₃ : ℤ} (val_fld_2332 : j₂ + coreArithmeticDef_400 (1 / 20) h₀ < j₃ - coreArithmeticDef_400 (1 / 20) h₀) {A α : ℕ}
    (hα : α < A) :
    ∃ p q : ℤ, j₂ - coreArithmeticDef_400 (1 / 20) h₀ ≤ p ∧ p ≤ j₂ + coreArithmeticDef_400 (1 / 20) h₀ ∧
      j₃ - coreArithmeticDef_400 (1 / 20) h₀ ≤ q ∧ q ≤ j₃ + coreArithmeticDef_400 (1 / 20) h₀ ∧
      ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * IsLogLtPred2 e (1 / 20) h₀ β' j₂ j₃ μ ↔
        β' * Real.exp (p * h₀) ≤ μ ∧ μ < β' * Real.exp (q * h₀)) := by
  have hA : (0 : ℝ) < A := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hα)
  have h_log_height_hyp : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := convex_measure_iff_of_mono_lem (F := sumDef_582 e (1 / 20) h₀ j₂ j₃)
    (lo := j₂ - coreArithmeticDef_400 (1 / 20) h₀) (b := j₂ + coreArithmeticDef_400 (1 / 20) h₀)
    (c := j₃ - coreArithmeticDef_400 (1 / 20) h₀) (hi := j₃ + coreArithmeticDef_400 (1 / 20) h₀) val_fld_2332 (by omega)
    (fun t ht => convex_measure_eq_zero_lem_828 he (by norm_num) (by norm_num) hh
      (fun hm => by rw [Set.mem_Ico] at hm; omega))
    (fun t ht => convex_measure_eq_zero_lem_828 he (by norm_num) (by norm_num) hh
      (fun hm => by rw [Set.mem_Ico] at hm; omega))
    (fun t core_arithmetic_eq_lem_1284 polynomial_rings_eq_lem_2624 => convex_measure_eq_lem_2484 he (by norm_num) (by norm_num) hh h_log_height_hyp (Set.mem_Ico.2 ⟨core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩))
    (mono_prop_lem he (by norm_num) (by norm_num) hh j₂ j₃)
    (convex_measure_prop_lem_1712 he (by norm_num) (by norm_num) hh j₂ j₃)
    (y := ((α : ℝ) + 1) / A) (by positivity)
    (by rw [div_le_one hA]; exact_mod_cast hα)
  refine ⟨p, q, h1, h2, h3, h4, fun μ hμ => ?_⟩
  rw [IsLogLtPred2, if_pos hμ, ← log_exp_iff_lem hβ' hh hμ p, ← log_exp_iff_lem_12 hβ' hh hμ q, ← h5,
    div_le_iff₀ hA]
  constructor <;> intro h <;> linarith

theorem schemesCurvesDef_22 (he : ConvexMeasureNs466 (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    (j₂ j₃ : ℤ) {μ : ℝ} (hμ : 0 < μ) (h0 : 0 < IsLogLtPred2 e (1 / 20) h₀ β' j₂ j₃ μ)
    (h1 : IsLogLtPred2 e (1 / 20) h₀ β' j₂ j₃ μ < 1) :
    (β' * Real.exp (((j₂ - coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ < β' * Real.exp (((j₂ + coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ∨
      (β' * Real.exp (((j₃ - coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ < β' * Real.exp (((j₃ + coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) := by
  have h_log_height_hyp : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  rw [IsLogLtPred2, if_pos hμ] at h0 h1
  rw [← log_exp_iff_lem hβ' hh hμ, ← log_exp_iff_lem_12 hβ' hh hμ, ← log_exp_iff_lem hβ' hh hμ,
    ← log_exp_iff_lem_12 hβ' hh hμ]
  set t := ⌊Real.log (μ / β') / h₀⌋
  by_cases ha : t < j₂ - coreArithmeticDef_400 (1 / 20) h₀ ∨ j₃ + coreArithmeticDef_400 (1 / 20) h₀ ≤ t
  · exfalso
    have := convex_measure_eq_zero_lem_828 he (by norm_num) (by norm_num) hh (j₁ := j₂) (j₂ := j₃) (t := t)
      (fun hm => by rw [Set.mem_Ico] at hm; omega)
    linarith
  · by_cases hb : j₂ + coreArithmeticDef_400 (1 / 20) h₀ ≤ t ∧ t < j₃ - coreArithmeticDef_400 (1 / 20) h₀
    · exfalso
      have := convex_measure_eq_lem_2484 he (by norm_num) (by norm_num) hh h_log_height_hyp (Set.mem_Ico.2 hb)
      linarith
    · omega

theorem exp_lt_lem_36 (he : ConvexMeasureNs466 (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ j₃ : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (h0 : 0 < IsLogLtPred2 e (1 / 20) h₀ β' j₂ j₃ μ) :
    μ < β' * Real.exp (((j₃ + coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by
  rw [IsLogLtPred2, if_pos hμ] at h0
  rw [← log_exp_iff_lem_12 hβ' hh hμ]
  by_contra hc
  push Not at hc
  have := convex_measure_eq_zero_lem_828 he (by norm_num) (by norm_num) hh (j₁ := j₂) (j₂ := j₃)
    (t := ⌊Real.log (μ / β') / h₀⌋) (fun hm => by rw [Set.mem_Ico] at hm; omega)
  linarith

theorem convex_measure_eq_of_exp_lem_4 (he : ConvexMeasureNs466 (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    {j₂ j₃ : ℤ} (hj₂ : 0 ≤ j₂) (hj₂₃ : j₂ ≤ j₃) {μ : ℝ} (hμ : 0 < μ)
    (hlo : β' * Real.exp (((coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ)
    (hhi : μ < β' * Real.exp (((j₃ - coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) :
    IsLogLtPred2 e (1 / 20) h₀ β' 0 j₂ μ = 1 - IsLogLtPred2 e (1 / 20) h₀ β' j₂ j₃ μ := by
  have h_log_height_hyp : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  rw [← log_exp_iff_lem hβ' hh hμ] at hlo
  rw [← log_exp_iff_lem_12 hβ' hh hμ] at hhi
  rw [IsLogLtPred2, IsLogLtPred2, if_pos hμ, if_pos hμ]
  have matrix_linear_le_lem_250 := convex_measure_eq_lem_5298 (e := e) (η := 1 / 20) (h := h₀) hj₂ hj₂₃ ⌊Real.log (μ / β') / h₀⌋
  rw [convex_measure_eq_lem_2484 he (by norm_num) (by norm_num) hh h_log_height_hyp (j₁ := 0) (j₂ := j₃)
    (Set.mem_Ico.2 ⟨by omega, by omega⟩)] at matrix_linear_le_lem_250
  linarith

theorem convex_measure_eq_zero_of_exp_lem_4 (he : ConvexMeasureNs466 (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (hhi : β' * Real.exp (((j₂ + coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ) :
    IsLogLtPred2 e (1 / 20) h₀ β' 0 j₂ μ = 0 := by
  rw [← log_exp_iff_lem hβ' hh hμ] at hhi
  rw [IsLogLtPred2, if_pos hμ]
  exact convex_measure_eq_zero_lem_828 he (by norm_num) (by norm_num) hh (fun hm => by rw [Set.mem_Ico] at hm; omega)

theorem convex_measure_eq_zero_of_exp_lem_6 (he : ConvexMeasureNs466 (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ : ℤ) {μ : ℝ}
    (hlo : μ < β' * Real.exp (((-(coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℤ) : ℝ) * h₀)) :
    IsLogLtPred2 e (1 / 20) h₀ β' 0 j₂ μ = 0 := by
  unfold IsLogLtPred2
  split_ifs with hμ
  · rw [← log_exp_iff_lem_12 hβ' hh hμ] at hlo
    exact convex_measure_eq_zero_lem_828 he (by norm_num) (by norm_num) hh (fun hm => by rw [Set.mem_Ico] at hm; omega)
  · rfl

end ConvexMeasureNs1694
end AnalyticZeroFree
