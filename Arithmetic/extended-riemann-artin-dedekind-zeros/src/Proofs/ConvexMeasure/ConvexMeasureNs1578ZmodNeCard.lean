module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeMono
public import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CoreArithmetic.AnalyticZeroFreeSmul
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs230LogCardLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.CoreArithmetic.AnalyticZeroFreeSqrtLe192
public import Proofs.ConvexMeasure.CoreArithmeticNs2428SumLe320

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1578

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable (w : AnalyticZeroFree.CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem zmod_ne_of_card_lem {sc : CoreArithmeticNs3364} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) {X : ∀ α, towerBound → ZMod (q α)} (hX : MatrixLinearNs1134 fun ω α => X α ω)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) :
    sc.ω.ConvexMeasureNs2124 (1 / 8) fun P =>
      ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω α => E α ω) →
        (∀ α, card_abs_prod_le_lem (fun ω => E α ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (X α)) ω) ≤ sc.τ) →
        dist (w.A.primeDef_126 P (w.IsZmodEqPred2 J X)) (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (E α)) ≤
          22 * Fintype.card σ * sc.e := by
  classical
  set N := Fintype.card σ with h_step_hyp_12946
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have h_ideal_eq_hyp_18 : sc.e ≤ 1 / sc.T := sc.tot_deg_le_lem_36
  have he1 : sc.e ≤ 1 / 100 := h_ideal_eq_hyp_18.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hG : 100 ≤ sc.G := hT.trans h_step_hyp_47444
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.matrix_linear_eq_lem_1110 sc.ω (Q := fun _ => True)
      fun _ _ => trivial) (by norm_num) ?_
    intro P _ _ E _ _
    have h_step_hyp_45964 : w.IsZmodEqPred2 J X = 0 := by
      unfold CombinatoricsGraphNs232.IsZmodEqPred2 core_arithmetic_prop_lem_1546
      simp [Finset.univ_eq_empty]
    have val_fld_5594 : (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (E α)) = 0 := by
      unfold core_arithmetic_prop_lem_1546
      simp [Finset.univ_eq_empty]
    have val_fld_4070 : (N : ℝ) = 0 := by simp [h_step_hyp_12946, Fintype.card_eq_zero]
    rw [h_step_hyp_45964, val_fld_5594, val_fld_4070]
    have h1 : dist (w.A.primeDef_126 P 0) 0 = norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P 0) := rfl
    have h2 : norm_integral_eq_of_measurable_lem (0 : w.A.M.F) = dist (0 : w.A.M.F) 0 := rfl
    rw [h1, MatrixLinearNs110.convex_measure_eq_lem_3584, h2, dist_self]
    norm_num
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have h_le_hyp_13202 : sc.e ≤ N * sc.e := le_mul_of_one_le_left he.le hN1
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left h_ideal_eq_hyp_18 (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have h_dvd_hyp_186 : 10 * (N : ℝ) ≤ sc.G := hN.trans h_step_hyp_47444
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 (X α) := convex_measure_prop_of_zmod_lem_206 hX
  obtain ⟨-, hcomm⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := N) le_rfl Fintype.card_pos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_step_hyp_7040 α)) (fun α _ => (J α).approx _ (h_step_hyp_7040 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he (by linarith) (by positivity) rfl
    (log_le_lem_132 hG he he1 hN1 h_dvd_hyp_186 sc.prop_fld_1558)
  simp only [one_smul] at hcomm
  have h_step_hyp_38256 : sc.ω.ConvexMeasureNs2124 (∑ _α ∈ Finset.univ, sc.e) fun P => ∀ α ∈ Finset.univ,
      ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 (X α)) →
        dist (w.A.primeDef_126 P ((J α).Y (X α))) (w.cone_2 P sc.n (a α) E) ≤ sc.e :=
    ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω Finset.univ (fun _ => sc.e)
      (fun α P => ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 (X α)) →
        dist (w.A.primeDef_126 P ((J α).Y (X α))) (w.cone_2 P sc.n (a α) E) ≤ sc.e)
      fun α _ => (J α).names (X α) (h_step_hyp_7040 α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_hyp_12946] at h_step_hyp_38256
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω h_step_hyp_38256 hcomm) (by linarith) ?_
  rintro P - ⟨h_mem_hyp_3346, hPc⟩ E h_step_hyp_57612 h_le_hyp_11748
  set C := core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (E α) with h_step_hyp_20810
  set PolynomialRingsNs1604 := core_arithmetic_prop_lem_1546 Finset.univ fun α => w.A.primeDef_126 P ((J α).Y (X α)) with h_step_hyp_8836
  have zmodDef_324 : dist C PolynomialRingsNs1604 ≤ N * sc.e := by
    have h1 := ArtinDedekindLSeries.CoreArithmeticNs2428.sum_le_lem_320 Finset.univ
      (fun α => w.cone_2 P sc.n (a α) (E α)) (fun α => w.A.primeDef_126 P ((J α).Y (X α)))
    have h2 : ∑ α ∈ Finset.univ, dist (w.cone_2 P sc.n (a α) (E α)) (w.A.primeDef_126 P ((J α).Y (X α))) ≤
        ∑ _α ∈ Finset.univ, sc.e := Finset.sum_le_sum fun α hα => by
      rw [dist_comm]
      exact h_mem_hyp_3346 α hα (E α) ⟨convex_measure_prop_of_zmod_lem_206 h_step_hyp_57612 α, h_le_hyp_11748 α⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_hyp_12946] at h2
    linarith only [h1, h2]
  have h_step_hyp_29856 : dist PolynomialRingsNs1604 (w.A.primeDef_126 P (w.IsZmodEqPred2 J X)) ≤ 20 * N * sc.e + sc.e / 4 := by
    rw [dist_comm]; exact hPc
  have t := dist_triangle (w.A.primeDef_126 P (w.IsZmodEqPred2 J X)) PolynomialRingsNs1604 C
  rw [dist_comm (w.A.primeDef_126 P (w.IsZmodEqPred2 J X)) PolynomialRingsNs1604, dist_comm PolynomialRingsNs1604 C] at t
  linarith only [t, zmodDef_324, h_step_hyp_29856, h_le_hyp_13202, he]

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1578
