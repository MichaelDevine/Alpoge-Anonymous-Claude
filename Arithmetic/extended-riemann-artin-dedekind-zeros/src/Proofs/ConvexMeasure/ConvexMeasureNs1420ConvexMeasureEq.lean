module

public import Proofs.ConvexMeasure.FilterExpEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1862BoundsConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureHelpersNsConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1420

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private theorem convex_measure_eq_lem_2146 (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 : ℕ) :
    ConvexMeasureNs1862.IsExpEqPred g i₀ kl val_fld_1420 = ArtinDedekindLSeries.Filter.IsExpEqPred g i₀ kl val_fld_1420 := by
  have hf : Monotone fun i : ℕ => g.β * Real.exp ((i : ℝ) * g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.val_fld_6058.le)) g.val_fld_5168.le
  have h := hf.biUnion_Ico_Ioc_map_succ (i₀ - kl) (i₀ + val_fld_1420)
  unfold ConvexMeasureNs1862.IsExpEqPred ArtinDedekindLSeries.Filter.IsExpEqPred
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, CoreArithmeticNs2422.absDef_114, Order.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, exists_prop]

private theorem card_le_lem_1160 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {F M : ℝ} (Y : ∀ α, ConvexMeasureNs1988 w (Γ α)) (c : σ → ℝ≥0) (hc : ∀ α, (c α : ℝ) ≤ M)
    (hY : ∀ α (Z : towerBound → Γ α), MatrixLinearNs1134 Z → norm_integral_eq_of_measurable_lem ((Y α).Y Z) ≤ F) (X : towerBound → ∀ α, Γ α) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul (c α) (Y α)).Y X) ≤ Fintype.card σ * (M * F) := by
  show norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun α => (c α) • (Y α).Y fun o => X o α) ≤ _
  refine (ArtinDedekindLSeries.ConvexMeasureHelpersNs.sum_le_lem_558 _ _).trans ?_
  have h_step_hyp_7040 := ((convex_measure_iff_lem_316 (E := fun α o => X o α)).mp hX).1
  calc ∑ α, norm_integral_eq_of_measurable_lem (c α • (Y α).Y fun o => X o α) ≤ ∑ _α : σ, M * F := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [convex_measure_eq_lem_6884]
        exact mul_le_mul (hc α) (hY α _ (h_step_hyp_7040 α)) (convex_measure_eq_zero_lem_728 _) (le_trans (NNReal.coe_nonneg _) (hc α))
    _ = Fintype.card σ * (M * F) := by simp

private theorem exp_le_lem_82 (m i : ℕ) : (((m : ℝ≥0) - (i : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := by
  have h : (m : ℝ≥0) - (i : ℝ≥0) ≤ m := tsub_le_self
  exact_mod_cast h

private theorem convex_measure_prop_lem_288 {sc : CoreArithmeticNs3364} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) a) {F : ℝ}
    (matrix_eq_zero_lem_168 : ∀ i (Z : towerBound → ZMod (Q i)), MatrixLinearNs1134 Z → norm_integral_eq_of_measurable_lem ((J i).Y Z) ≤ F) (v : Node2)
    (X : towerBound → MatrixLinearNs796 (κ := κ) Q) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((convexMeasureDef_134 (κ := κ) J v).Y X) ≤ (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * (m * F) := by
  cases v with
  | some b =>
    exact card_le_lem_1160 (fun α : MatrixLinearNs1586 κ m => (J α.2).toArtinGaloisNs814.toConvexMeasureNs1988) (fun α => (m : ℝ≥0) - (α.2 : ℕ))
      (fun α => exp_le_lem_82 m α.2) (fun α Z IsConvexMeasureExistsPred82 => matrix_eq_zero_lem_168 α.2 Z IsConvexMeasureExistsPred82) (fun o => combinatorics_graph_eq_lem_26 b (X o))
      (PolynomialRingsNs52.convex_measure_eq_lem_5558 (matrix_linear_eq_of_bij_lem (bij_prop_lem_62 b)) X hX)
  | none =>
    exact card_le_lem_1160 (fun α : MatrixLinearNs1586 κ m => (J (Fin.rev α.2)).toArtinGaloisNs814.toConvexMeasureNs1988)
      (fun α => (m : ℝ≥0) - (α.2 : ℕ)) (fun α => exp_le_lem_82 m α.2)
      (fun α Z IsConvexMeasureExistsPred82 => matrix_eq_zero_lem_168 (Fin.rev α.2) Z IsConvexMeasureExistsPred82) (fun o => bijZmodDef (X o))
      (PolynomialRingsNs52.convex_measure_eq_lem_5558 (matrix_linear_eq_of_bij_lem bij_zmod_eq_lem_4) X hX)

private theorem convex_measure_le_of_zmod_lem_18 {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    (J : w.ConvexMeasureNs1206 sc q a) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 ≤ sumIntegralDef sc.n a a + 100 := by
  have h := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w J hX
  obtain ⟨val_fld_5822, -, he⟩ := hT
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) val_fld_5822
  have h_le_hyp_14072 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_5822
  have he1 : sc.e ≤ sc.T⁻¹ := by
    refine he.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h_le_hyp_14072 (by norm_num)
  have h_ideal_eq_hyp_18 : sc.e * sc.T ≤ 1 := by
    calc sc.e * sc.T ≤ sc.T⁻¹ * sc.T := mul_le_mul_of_nonneg_right he1 h_lt_hyp_1728.le
      _ = 1 := inv_mul_cancel₀ h_lt_hyp_1728.ne'
  have h2 := (abs_le.mp h).2
  nlinarith

theorem convex_measure_prop_lem_696 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc sc' : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl val_fld_1420 : ℕ} (hS : ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420) (hT' : ConvexMeasureNs1482.IsTendstoEqPred20 sc') (hn : sc'.n = m)
    (hϖ : (40 : ℝ) ≤ ϖ) (R' : ℕ) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.ConvexMeasureNs1206 sc' (Q' i) (Cone.IsPrimeZmodLtPred4 sc'.n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0))))
    (B : towerBound → MatrixLinearNs796 (κ := κ) Q') (hB : MatrixLinearNs1134 B) :
    norm_integral_eq_of_measurable_lem ((convexMeasureDef_418 (κ := κ) ϖ R' K).Y B) ≤ Θ ^ 6 := by
  have hΘ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_lt_hyp_78 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.val_fld_5624
  have h_step_hyp_9926 : sumIntegralDef sc'.n (Cone.IsPrimeZmodLtPred4 sc'.n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0)))
      (Cone.IsPrimeZmodLtPred4 sc'.n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0))) ≤ Θ * Θ := by
    have h := ArtinDedekindLSeries.ConvexMeasureHelpersNs.convex_measure_le_of_log_lem_8 (g := g) (m := sc'.n) (n := sc'.n) (i₀ := i₀) le_rfl hS.submodule_le_lem_178
      hS.ε_pos hS.card_le_lem_534 hS.log_eq_fld_2 hS.core_arithmetic_ne_lem_212
    rw [convex_measure_eq_lem_2146] at h
    refine h.trans ?_
    rw [hn]
    exact mul_le_mul hm hS.prop_fld_1544 (inv_nonneg.mpr hS.ε_pos.le) h_le_hyp_6660
  have hK : ∀ i (Z : towerBound → ZMod (Q' i)), MatrixLinearNs1134 Z → norm_integral_eq_of_measurable_lem ((K i).Y Z) ≤ 2 * Θ := by
    intro i Z IsConvexMeasureExistsPred82
    have h := convex_measure_le_of_zmod_lem_18 hT' (K i) IsConvexMeasureExistsPred82
    have h0 := convex_measure_eq_zero_lem_728 ((K i).Y Z)
    nlinarith
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
    simp only [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have hH : ∀ v (X : towerBound → MatrixLinearNs796 (κ := κ) Q'), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem ((convexMeasureDef_134 (κ := κ) K v).Y X) ≤ 4 * Θ ^ 4 := by
    intro v X hX
    refine (convex_measure_prop_lem_288 K hK v X hX).trans ?_
    have h1 : (m : ℝ) * (2 * Θ) ≤ Θ * (2 * Θ) := mul_le_mul_of_nonneg_right hm (by linarith)
    calc (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * (m * (2 * Θ)) ≤ (2 * Θ ^ 2) * (Θ * (2 * Θ)) :=
          mul_le_mul hcard h1 (by positivity) (by positivity)
      _ = 4 * Θ ^ 4 := by ring
  have hC := ArtinDedekindLSeries.ConvexMeasureHelpersNs.convex_measure_le_lem_618 h_lt_hyp_78 R' (fun v => convexMeasureDef_134 (κ := κ) K v) hH B hB
  have h_eq_hyp_4572 : norm_integral_eq_of_measurable_lem ((convexMeasureDef_418 (κ := κ) ϖ R' K).Y B) ≤ norm_integral_eq_of_measurable_lem ((convexMeasureDef_876 ϖ R' fun v => convexMeasureDef_134 (κ := κ) K v).Y B) :=
    ArtinDedekindLSeries.ConvexMeasureHelpersNs.convex_measure_le_lem_4090 _ hB.1 ((convexMeasureDef_876 ϖ R' fun v => convexMeasureDef_134 (κ := κ) K v).fix B hB)
  have h_le_hyp_12202 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
    rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
    linarith
  have h_le_hyp_7448 : 1 ≤ Θ ^ 4 := one_le_pow₀ (by linarith)
  have core_arithmetic_eq_lem_23628 : Θ ^ 6 = Θ ^ 2 * Θ ^ 4 := by ring
  have h_le_hyp_2356 : 10000 ≤ Θ ^ 2 := by nlinarith
  have h7 : 10000 * Θ ^ 4 ≤ Θ ^ 2 * Θ ^ 4 := mul_le_mul_of_nonneg_right h_le_hyp_2356 (by linarith)
  linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1420
