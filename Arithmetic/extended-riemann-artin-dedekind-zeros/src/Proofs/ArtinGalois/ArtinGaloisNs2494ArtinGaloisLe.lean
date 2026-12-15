module

public import Proofs.ArtinGalois.ArtinGaloisNs2494ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3106 (E : SchemesCurvesNs564 L) {r q : ℕ} (σ : ℕ → ℝ) (X : towerBound → convexMeasureDef_696 E.w.D q)
    (V : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hA : ∀ j, σ j ≤ E.A)
    {δ : ℝ} (prop_fld_1244 : 0 ≤ δ) (hδ : ∀ j < r, dist (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) X)) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (IsArtinGaloisLePred82 E (j + 1) V)) ≤ δ) :
    dist (E.prodDef_2 σ r X) (artinGaloisDef_504 E σ V) ≤ E.A * δ := by
  unfold SchemesCurvesNs564.prodDef_2 artinGaloisDef_504
  refine (sum_le_lem_206 _ _ _).trans ?_
  have hΔ : ∀ a, (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) = σ a - σ (a + 1) :=
    fun a => Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ a)))
  calc ∑ j ∈ Finset.range r, dist ((σ j - σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) X))
          ((σ j - σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (IsArtinGaloisLePred82 E (j + 1) V))
      ≤ ∑ j ∈ Finset.range r, (σ j - σ (j + 1)) * δ := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, hΔ]
        exact mul_le_mul_of_nonneg_left (hδ j (Finset.mem_range.1 hj)) (sub_nonneg.2 (hσ (Nat.le_succ j)))
    _ = (σ 0 - σ r) * δ := by
        rw [← Finset.sum_mul, Finset.range_eq_Ico, sum_mem_lem_1948 σ (Nat.zero_le r)]
    _ ≤ E.A * δ := by
        rw [h0 r le_rfl, sub_zero]
        exact mul_le_mul_of_nonneg_right (hA 0) prop_fld_1244

theorem log_sqrt_card_le_lem_4 (E : SchemesCurvesNs564 L) {r q : ℕ} (σ : ℕ → ℝ) (X : towerBound → convexMeasureDef_696 E.w.D q)
    (V : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hA : ∀ j, σ j ≤ E.A)
    (hU : MatrixLinearNs1134 V) {δ : ℝ} (prop_fld_1244 : 0 ≤ δ)
    (hδ : ∀ j < r, dist (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) X)) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (IsArtinGaloisLePred82 E (j + 1) V)) ≤ δ) :
    norm_integral_eq_of_measurable_lem (E.prodDef_2 σ r X) ^ 2 ≤
      Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 +
        E.A * δ * (2 * Real.sqrt (Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2) +
          E.A * δ) := by
  set B := Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 with hB
  have hC := log_card_sum_le_lem_4 E σ hσ h0 hU
  have hd := artin_galois_le_lem_3106 E σ X V hσ h0 hA prop_fld_1244 hδ
  have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem (artinGaloisDef_504 E σ V) := dist_nonneg
  have hB0 : 0 ≤ B := (sq_nonneg _).trans hC
  have hs : norm_integral_eq_of_measurable_lem (artinGaloisDef_504 E σ V) ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hC
  have ht : norm_integral_eq_of_measurable_lem (E.prodDef_2 σ r X) ≤ Real.sqrt B + E.A * δ := by
    have := dist_triangle (E.prodDef_2 σ r X) (artinGaloisDef_504 E σ V) 0
    unfold norm_integral_eq_of_measurable_lem
    linarith [show dist (artinGaloisDef_504 E σ V) 0 = norm_integral_eq_of_measurable_lem (artinGaloisDef_504 E σ V) from rfl]
  have hP0 : 0 ≤ norm_integral_eq_of_measurable_lem (E.prodDef_2 σ r X) := dist_nonneg
  have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB0
  have h_step_hyp_37186 : 0 ≤ (E.A : ℝ) * δ := mul_nonneg E.A.2 prop_fld_1244
  calc norm_integral_eq_of_measurable_lem (E.prodDef_2 σ r X) ^ 2 ≤ (Real.sqrt B + E.A * δ) ^ 2 := pow_le_pow_left₀ hP0 ht 2
    _ = B + E.A * δ * (2 * Real.sqrt B + E.A * δ) := by rw [add_sq, hsq]; ring

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494

end
