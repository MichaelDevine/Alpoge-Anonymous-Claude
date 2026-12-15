module
public import Proofs.ConvexMeasure.ConvexMeasureNs508ConvexMeasureNs326
import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists12
import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists22
import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart15
import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem log_prop_lem {S S₁ δ : ℝ} (hr : ConvexMeasureNs326 S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.ConvexMeasureNs14 x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S / 4) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) {v s : w.A.M.F} {σ : ℝ}
    (hσ : 1 ≤ σ) (h_step_hyp_15786 : σ ≤ S₁) (hs : IsRat w.d s (20 * σ * (1 + Real.log (σ / δ))) (2000 * (σ + 1)))
    (artin_galois_eq_lem_3870 : dist s v ≤ δ) {η : ℝ} (hη : 1 / S ≤ η) (h_le_hyp_6070 : η ≤ 1) :
    w.ConvexMeasureNs14 (x ⊞₂ ρ • v) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + η)
      (D + 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) (o + ρ * δ + η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.coeff_nat_deg_sum_iff_lem
  obtain ⟨h1, h_le_hyp_4916, hS, prop_fld_1244, hinv, val_fld_1682, h_le_hyp_11772⟩ := hr.core_arithmetic_exists_lem_20
  have hS₁ := hr.prop_fld_2148
  have h5 := hr.combinatorics_graph_le_lem_2402
  have hδ1 := hr.prop_fld_2226
  have h_lt_hyp_894 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_le_hyp_11230 : σ / δ ≤ 4 * S₁ ^ 2 := by
    rw [div_le_iff₀ prop_fld_1244]
    nlinarith
  have hln : Real.log (σ / δ) ≤ 4 * S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) prop_fld_1244)).trans (by linarith)
  have h_log_le_hyp_190 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prop_fld_1244]; linarith)
  set PolynomialRingsNs1156 := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have h_lt_hyp_906 : 0 ≤ PolynomialRingsNs1156 := by positivity
  have h_le_hyp_15238 : PolynomialRingsNs1156 ≤ 100 * S₁ ^ 3 := by
    have : PolynomialRingsNs1156 ≤ 20 * S₁ * (1 + 4 * S₁ ^ 2) := by
      rw [hRs]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have h_le_hyp_13858 : ρ * PolynomialRingsNs1156 ≤ 100 * S₁ ^ 4 := by
    calc ρ * PolynomialRingsNs1156 ≤ S₁ * (100 * S₁ ^ 3) := mul_le_mul hρ h_le_hyp_15238 h_lt_hyp_906 (by linarith)
      _ = 100 * S₁ ^ 4 := by ring
  have h_eq_hyp_7468 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have val_fld_1558 : 100 * S₁ ^ 4 ≤ S := by
    have : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
      have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
        _ = S₁ ^ 5 := by ring
    linarith
  have hS2 : 4000 * S₁ ^ 2 ≤ S := by
    have : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have h_eq_hyp_8132 : S ^ 10 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨u, hu, hud, -⟩ := log_exists_lem_22 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS hη h_le_hyp_6070 (by linarith) (by linarith) (by linarith)
    (by linarith) h_eq_hyp_8132 hr' (IsRat.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 hs ρ)
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * PolynomialRingsNs1156 = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have h_le_hyp_4022 : 0 ≤ Real.log S := by linarith
    have h_step_hyp_27294 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
    have h_le_hyp_12202 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hR1 : R + ρ * PolynomialRingsNs1156 + 1 ≤ 102 * S₁ ^ 4 := by
      have : S₁ ≤ S₁ ^ 4 := by
        calc S₁ = S₁ ^ 1 := (pow_one     S₁).symm
          _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      linarith
    have hA : ρ * (2000 * (σ + 1)) ≤     4000 * S₁ ^ 4 * Real.log S := by
      have : 4000 * S₁ ^ 2 ≤ 4000 * S₁   ^ 4 * Real.log S := by
        have := mul_le_mul h_le_hyp_12202 val_fld_1682 (by norm_num) (by positivity)
        nlinarith
      linarith
    have hB : 10 ^ 4 * (R + ρ * PolynomialRingsNs1156 + 1) * Real.log S ≤ 10 ^ 4 * (102 * S₁ ^ 4) * Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) h_le_hyp_4022
    nlinarith
  · show dist u (x ⊞₂ ρ • v) ≤ o + ρ * δ + η
    have e1 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 r (ρ • s) x (ρ • v)
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at e1
    have e2 := mul_le_mul_of_nonneg_left artin_galois_eq_lem_3870 h_lt_hyp_894
    have matrix_linear_eq_lem_9940 := dist_triangle u (r ⊞₂ ρ • s) (x ⊞₂ ρ • v)
    nlinarith


theorem log_prop_of_card_lem {S S₁ δ : ℝ} (hr : ConvexMeasureNs326 S S₁ δ) {η : ℝ} (hη : 1 / (8 * S₁) ≤ η) (h_le_hyp_6070 : η ≤ 1)
    {Γ : Type} [Fintype Γ] {X : towerBound → Γ} (hX : MatrixLinearNs1134 X) {x : w.A.M.F} (hx : ConvexMeasureConeNs2 X x) (θ : ℝ≥0)
    (hθ : (θ : ℝ) ≤ S₁) {σ : ℝ} (hσ : 1 ≤ σ) (h_step_hyp_15786 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2)
    {R D o : ℝ} (h : w.ConvexMeasureNs14 x R D o) (hR' : R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 2 * η ≤ S₁)
    (hD : D ≤ S / 4) :
    w.ConvexMeasureNs14 (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ x) (R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 2 * η)
      (D + S₁ ^ 6 * Real.log S) (o + θ * δ + 3 * η) := by
  obtain ⟨h1, h_le_hyp_4916, hS, prop_fld_1244, hinv, val_fld_1682, h_le_hyp_11772⟩ := hr.core_arithmetic_exists_lem_20
  have hS₁ := hr.prop_fld_2148
  have h5 := hr.combinatorics_graph_le_lem_2402
  have hδ1 := hr.prop_fld_2226
  have h_log_hyp_372 := hr.log_le_lem_222
  have hind : MatrixLinearNs370.Indep X (fun _ : towerBound => ()) := by
    refine ⟨hX.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1278 (A := fun ω => (fun _ : towerBound => ()) ω = z) (fun _ => Subsingleton.elim _ _), mul_one]
    exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 (fun ω => ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩)
  obtain ⟨B, hB, -⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hX hind
  have h_eq_hyp_4572 : core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ x = absDef_484 X (x ⊞₂ θ • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := abs_le_lem_1736 hB hx θ
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤ σ := by
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ^ 2 ≤ σ ^ 2 := by rw [convex_measure_eq_lem_5852 hX.1, MatrixLinearNs1134.H hX]; exact hH
    nlinarith [convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X)]
  have hnN : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) = norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := by
    have ho : B.top w.A.toConvexMeasureNs210 ⊞₂ B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 = 0 := WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := w.A.toConvexMeasureNs210) B
    have e := convex_measure_le_lem_3588 (B.top w.A.toConvexMeasureNs210) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)
    rw [ho] at e
    have e2 := convex_measure_le_lem_3588 (0 : w.A.M.F) (B.top w.A.toConvexMeasureNs210)
    rw [convex_measure_eq_lem_2438] at e2
    rw [← e, dist_comm, e2, WittSubspaceNs122.Is.top hB]
  have h_step_hyp_15458 : ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).move B.g.1).CombinatoricsGraphNs34 := (convex_measure_eq_lem_3806 B.I).move B.g.2
  have hneg : B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 = w.A.toConvexMeasureNs210.F ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).move B.g.1) := by
    rw [WittSubspaceNs122.mvpoly_poly_eq_lem_14, convexMeasureDef_424]
    exact convex_measure_eq_lem_3964 B.g (convex_measure_eq_lem_3806 B.I)
  obtain ⟨s, hs, artin_galois_eq_lem_3870, -⟩ := prime_le_of_log_lem_2 w.witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_15458 hσ prop_fld_1244 hδ1 (by
    show norm_integral_eq_of_measurable_lem (w.A.toConvexMeasureNs210.F _) ≤ σ
    rw [← hneg, hnN]; exact h_ne_zero_hyp_980)
  rw [← hneg] at artin_galois_eq_lem_3870
  have h_lt_hyp_1032 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have h_mem_hyp_4296 : 1 / S ≤ η := le_trans (one_div_le_one_div_of_le (by positivity) h_le_hyp_4916) hη
  have h_log_le_hyp_190 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prop_fld_1244]; linarith)
  have h_lt_hyp_906 : 0 ≤ 20 * (θ : ℝ) * σ * (1 + Real.log (σ / δ)) := by positivity
  have hA1 := log_prop_lem hr h (by linarith) hD θ hθ hσ h_step_hyp_15786 hs artin_galois_eq_lem_3870 h_mem_hyp_4296 h_le_hyp_6070
  have h_le_hyp_4022 : 0 ≤ Real.log S := by linarith
  have h_le_hyp_2956 : 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S ≤ S₁ ^ 6 * Real.log S := by
    have : 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ ^ 6 := by
      have hsq : (2 * 10 ^ 6 : ℝ) ≤ S₁ ^ 2 := by nlinarith
      have h_eq_hyp_5498 : 0 ≤ S₁ ^ 4 := by positivity
      calc 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := mul_le_mul_of_nonneg_right hsq h_eq_hyp_5498
        _ = S₁ ^ 6 := by ring
    exact mul_le_mul_of_nonneg_right this h_le_hyp_4022
  have hA2 := log_prop_lem_46 hr hA1 (by linarith) (by nlinarith) hX.1 hη h_le_hyp_6070
  rw [h_eq_hyp_4572]
  obtain ⟨u, hu, hud⟩ := hA2
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · linarith
  · have : 2 * 10 ^ 6 * S₁ ^ 4 + 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ ^ 6 := by
      have h_step_hyp_6076 : 2 * 10 ^ 8 * S₁ ^ 5 + 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ * S₁ ^ 5 := by
        have h_le_hyp_3688 : S₁ ^ 4 ≤ S₁ ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
        have h_le_hyp_7904 : 0 ≤ S₁ ^ 5 := by positivity
        nlinarith
      calc _ ≤ S₁ * S₁ ^ 5 := by linarith
        _ = S₁ ^ 6 := by ring
    nlinarith
  · linarith

end ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs508
