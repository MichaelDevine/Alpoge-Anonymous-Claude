module

public import Proofs.ArtinGalois.SchemesCurvesNs564Index
import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
import Proofs.ConvexMeasure.ConvexMeasureNs1634LocalLogLtPred4

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs150.ArtinGaloisNs2426

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CoreArithmeticNs2976

open Classical

theorem artin_galois_lt_lem_662 (E : SchemesCurvesNs564 L) (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (τ' : L ≃ₐ[ℚ] L) (d : ℕ) (μ : ℝ) :
    (E.IsSubmoduleIffPred (SchemesCurvesNs564.artinGaloisDef_1080 τ j f) τ' d μ : ℝ) =
      if τ' = τ ∧ d < f ∧ j < E.CoreArithmeticNs2718 then (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ) μ else 0 := by
  have h : ∀ j' : ℕ, (if d < SchemesCurvesNs564.artinGaloisDef_1080 τ j f τ' j' then (E.artinGaloisDef_566 j').indicator (1 : ℝ → ℝ≥0) μ
      else 0) = if j' = j then (if τ' = τ ∧ d < f then (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ≥0) μ else 0)
      else 0 := by
    intro j'
    by_cases hj : j' = j
    · subst hj
      by_cases hτ : τ' = τ <;> simp [SchemesCurvesNs564.artinGaloisDef_1080, hτ]
    · simp [SchemesCurvesNs564.artinGaloisDef_1080, hj]
  simp only [SchemesCurvesNs564.IsSubmoduleIffPred]
  rw [Finset.sum_congr rfl fun j' _ => h j']
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  by_cases hμ : μ ∈ E.artinGaloisDef_566 j <;> by_cases hτ : τ' = τ <;> by_cases hd : d < f <;>
    by_cases hj : j < E.CoreArithmeticNs2718 <;> simp [hμ, hτ, hd, hj]

theorem artin_galois_le_lem_3730 (E : SchemesCurvesNs564 L) : 0 ≤ E.artinGaloisDef_610 := by
  have h2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.prop_fld_1156
  show 0 ≤ ((E.N₁ : ℝ) - 1) * E.g.η
  exact mul_nonneg (by linarith) E.g.val_fld_6058.le

theorem integral_lt_lem_16 (E : SchemesCurvesNs564 L) (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (τ' : L ≃ₐ[ℚ] L) (d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (E.IsSubmoduleIffPred (SchemesCurvesNs564.artinGaloisDef_1080 τ j f) τ' d μ : ℝ) *
        E.IsSubmoduleIffPred (SchemesCurvesNs564.artinGaloisDef_1080 τ j f) τ' d μ / μ =
      if τ' = τ ∧ d < f ∧ j < E.CoreArithmeticNs2718 then E.artinGaloisDef_610 else 0 := by
  simp_rw [artin_galois_lt_lem_662]
  by_cases h : τ' = τ ∧ d < f ∧ j < E.CoreArithmeticNs2718
  · simp only [if_pos h]
    have hlo : 0 < E.expDef_24 j := mul_pos E.g.val_fld_5168 (Real.exp_pos _)
    have e : (fun μ : ℝ => (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ) μ * (E.artinGaloisDef_566 j).indicator 1 μ / μ) =
        fun μ => (Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610)).indicator (1 : ℝ → ℝ) μ * 1 / μ := by
      funext μ
      rw [ConvexMeasureNs1634.exp_mono_eq_lem_2 E j]
      by_cases hμ : μ ∈ Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610) <;> simp [hμ]
    rw [e, ConvexMeasureNs1634.log_integral_eq_lem_12 hlo
      (le_mul_of_one_le_right hlo.le (Real.one_le_exp (artin_galois_le_lem_3730 E))),
      mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
  · simp only [if_neg h, mul_zero, zero_div, integral_zero]

theorem artin_galois_le_lem_2926 (E : SchemesCurvesNs564 L) (τ : L ≃ₐ[ℚ] L) (j f m : ℕ) :
    sumDef_634 m (E.IsSubmoduleIffPred (SchemesCurvesNs564.artinGaloisDef_1080 τ j f)) (E.IsSubmoduleIffPred (SchemesCurvesNs564.artinGaloisDef_1080 τ j f)) ≤
      f * ((E.N₁ : ℝ) * E.g.η) := by
  have hlen := artin_galois_le_lem_3730 E
  unfold sumDef_634 sumIntegralDef
  simp_rw [integral_lt_lem_16]
  have h_abs_hyp_36 : ∀ (τ' : L ≃ₐ[ℚ] L) (d : ℕ), (if τ' = τ ∧ d < f ∧ j < E.CoreArithmeticNs2718 then E.artinGaloisDef_610 else 0) ≤
      if τ' = τ then E.artinGaloisDef_610 * (if (d : ℝ) < f then 1 else 0) else 0 := by
    intro τ' d
    by_cases hτ : τ' = τ <;> by_cases hd : d < f <;> by_cases hj : j < E.CoreArithmeticNs2718 <;> simp [hτ, hd, hj, hlen]
  have matrix_eq_zero_lem_168 : E.artinGaloisDef_610 ≤ E.N₁ * E.g.η := by
    show ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η
    exact mul_le_mul_of_nonneg_right (by linarith) E.g.val_fld_6058.le
  calc ∑ τ', ∑ d ∈ Finset.range m, (if τ' = τ ∧ d < f ∧ j < E.CoreArithmeticNs2718 then E.artinGaloisDef_610 else 0)
      ≤ ∑ τ', ∑ d ∈ Finset.range m, (if τ' = τ then E.artinGaloisDef_610 * (if (d : ℝ) < f then 1 else 0) else 0) :=
        Finset.sum_le_sum fun τ' _ => Finset.sum_le_sum fun d _ => h_abs_hyp_36 τ' d
    _ = E.artinGaloisDef_610 * ∑ d ∈ Finset.range m, (if (d : ℝ) < f then (1 : ℝ) else 0) := by
        rw [Finset.sum_eq_single τ (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ τ) h)]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => if_pos rfl
    _ ≤ E.artinGaloisDef_610 * f := mul_le_mul_of_nonneg_left (ConvexMeasureNs1634.sum_le_lem_54 m f) hlen
    _ ≤ f * ((E.N₁ : ℝ) * E.g.η) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 (Nat.cast_nonneg _)

end CoreArithmeticNs2976

theorem artin_galois_le_lem_2754 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m q : ℕ) [NeZero q] (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (X : towerBound → convexMeasureDef_696 E.w.D q),
      E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (SchemesCurvesNs564.artinGaloisDef_1080 τ j f)) q → MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (SchemesCurvesNs564.artinGaloisDef_1080 τ j f)) q X) ^ 2 ≤
        f * ((E.N₁ : ℝ) * E.g.η) + (E.sc.T ^ 2)⁻¹ := by
  refine ⟨4, ?_⟩
  intro E hE m q _ τ j f X hF hX
  have h_eq_hyp_1426 : 4 ≤ E.matrixDef_284 := hE.1
  have norm_le_lem_26 : 2 ≤ E.matrixDef_284 := by omega
  have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (E.IsSubmoduleIffPred (SchemesCurvesNs564.artinGaloisDef_1080 τ j f)) :=
    ⟨hF.1, hF.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hF.2.2.2.1⟩
  have h1 := ArtinDedekindLSeries.ArtinGaloisNs36.abs_le_lem_436 E.ℛ (by omega) norm_le_lem_26 core_arithmetic_prop_lem_2528 core_arithmetic_prop_lem_2528 hF.2.2.2.2 hX
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at h1
  have h_eq_hyp_8490 := (abs_le.mp h1).2
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_6406 : 0 < E.sc.T ^ 2 := pow_pos (by linarith) 2
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 2)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
    have hp : E.sc.T ^ 4 ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 h_eq_hyp_1426
    have h4 : E.sc.e ≤ (E.sc.T ^ 4)⁻¹ := he.trans (inv_anti₀ (pow_pos (by linarith) 4) hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 4)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right h4 val_fld_6406.le
      _ = (E.sc.T ^ 2)⁻¹ := by
          rw [show E.sc.T ^ 4 = E.sc.T ^ 2 * E.sc.T ^ 2 by ring, mul_inv, mul_assoc, inv_mul_cancel₀ val_fld_6406.ne',
            mul_one]
  have hg := CoreArithmeticNs2976.artin_galois_le_lem_2926 E τ j f m
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs150.ArtinGaloisNs2426

end
