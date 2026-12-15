module

public import Proofs.CoreArithmetic.CoreArithmeticNs810SumLeFin
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3632CombinatoricsGraphEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3632CombinatoricsGraphLe
public import Proofs.CoreArithmetic.CoreArithmeticStepNs4StepCoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3632ArtinGaloisEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs524Log8

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810

theorem core_arithmetic_le_lem_3704 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : 7 * ConvexMeasureNs1482.tendstoDef sc 2 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_step_hyp_27294 : (7 : ℝ) ^ (14 : ℕ) ≤ sc.T :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (7 : ℝ) ≤ 10) 14).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT.1
  have h7 : (7 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 27) :=
    calc (7 : ℝ) = ((7 : ℝ) ^ (14 : ℕ)) ^ ((1 : ℝ) / 14) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ ((1 : ℝ) / 14) := Real.rpow_le_rpow (by positivity) h_step_hyp_27294 (by norm_num)
      _ ≤ sc.T ^ ((2 : ℝ) / 27) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hsplit : ConvexMeasureNs1482.tendstoDef sc 2 = ConvexMeasureNs1482.tendstoDef sc 3 * (sc.T ^ ((2 : ℝ) / 27))⁻¹ := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_neg val_fld_2864.le, ← Real.rpow_add val_fld_2864]
    norm_num
  have h3 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := Real.rpow_nonneg val_fld_2864.le _
  have hpos : 0 < sc.T ^ ((2 : ℝ) / 27) := Real.rpow_pos_of_pos val_fld_2864 _
  rw [hsplit]
  calc 7 * (ConvexMeasureNs1482.tendstoDef sc 3 * (sc.T ^ ((2 : ℝ) / 27))⁻¹) = ConvexMeasureNs1482.tendstoDef sc 3 * (7 / sc.T ^ ((2 : ℝ) / 27)) := by ring
    _ ≤ ConvexMeasureNs1482.tendstoDef sc 3 * 1 := by gcongr; rw [div_le_one hpos]; exact h7
    _ = ConvexMeasureNs1482.tendstoDef sc 3 := mul_one _

theorem core_arithmetic_eq_lem_12202 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q' q' : σ → ℕ} (b : Box Q') (c : Box q') :
    e.convexMeasureDef_64 (IsZmodZmodEqPred20 b c) = IsZmodZmodEqPred20 (e.convexMeasureDef_64 b) (e.convexMeasureDef_64 c) := by
  funext α
  by_cases h : e.IsCoreArithmeticExistsPred238 α <;> simp [CombinatoricsGraphPairNs.convexMeasureDef_64, IsZmodZmodEqPred20, h]

theorem core_arithmetic_prop_lem_2772 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ}
    {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) (he : ∀ b c, act b c = act' b c) : Le act' ξ y δ := by
  have h_eq_hyp_9734 : act = act' := funext fun b => funext fun c => he b c
  subst h_eq_hyp_9734
  exact h

theorem core_arithmetic_prop_of_card_lem_6 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ}
    {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)]
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a q) (h_le_hyp_7376 : e.MatrixLinearNs364 a Q) (matrix_linear_eq_lem_2406 : a ≤ 2) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hlo : 3 ≤ sc.lo)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (h_le_hyp_10888 : 1 ≤ Hn)
    (val_fld_2332 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (matrix_eq_zero_lem_168 : 4 ≤ J)
    (h_step_hyp_30378 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_log_hyp_150 : ∀ α, Real.log (e.matrix_linear_prop_lem_860 a Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {t : ℝ≥0} (ht : 1 ≤ t) (PolynomialRingsNs1604 R' : ℕ) {st st' : σ → ℕ → ℝ → ℝ≥0} (h_step_hyp_23598 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α))
    (J' : ∀ α, w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 a Q α) (st' α)) (h_step_hyp_48312 : ∀ π, w.ConvexMeasureNs1206 sc (Q (e.lo π)) (st' (e.lo π)))
    (Z : ConvexMeasureNs1988 w (Box q)) {d e₁ : ℝ}
    (hle : Le IsZmodZmodEqPred20 (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t PolynomialRingsNs1604 fun v =>
        tensorLiouvilleDef_10 (e.wittSubspaceDef_454 (ν v)) (e.core_arithmetic_prop_lem_1088 (ν v)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_23598 α).toArtinGaloisNs814.toConvexMeasureNs1988)) Z d)
    (h_step_hyp_47996 : MatrixLinearExpansionNs (tensorLiouvilleDef_10 (e.ex a wi) (e.convex_measure_prop_lem_310 h_le_hyp_7376 wi)
        (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t PolynomialRingsNs1604 fun v =>
          tensorLiouvilleDef_10 (e.wittSubspaceDef_454 (ν v)) (e.core_arithmetic_prop_lem_1088 (ν v)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_23598 α).toArtinGaloisNs814.toConvexMeasureNs1988)))
        (zmodDef_262 e h_le_hyp_7376 (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)) e₁) :
    Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988)
      (ideal_exists_lem 1 e.convexMeasureDef_64 e.polynomialRingsDef_204 (convex_measure_prop_lem_130 1 (e.convexMeasureDef_816 a wi) (tensorLiouvilleDef_10 (e.ex a wi) (e.convex_measure_prop_lem_310 ha wi) Z)))
      (d + 2 * e₁ + ConvexMeasureNs1482.tendstoDef sc 3 * Real.sqrt (Fintype.card σ) + 10 / t) := by
  classical
  rcases isEmpty_or_nonempty σ with h_zmod_eq_hyp_50 | h_step_hyp_12912
  · have hsub : ∀ M : σ → ℕ, Subsingleton (Box M) := fun M => ⟨fun x y => funext fun α => isEmptyElim α⟩
    refine ⟨fun c => ⟨fun x y _ => @Subsingleton.elim _ (hsub _) x y,
      fun x => ⟨x, @Subsingleton.elim _ (hsub _) _ _⟩⟩, fun A X h_log_hyp_334 => ?_⟩
    have hA : (fun o => IsZmodZmodEqPred20 (A o) (X o)) = A := funext fun o => @Subsingleton.elim _ (hsub _) _ _
    rw [hA, dist_self]
    have hd : 0 ≤ d := le_trans dist_nonneg (hle.2 (fun o => e.ex a wi (A o)) (fun o => e.ex a wi (X o))
      (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_log_hyp_334 ((Equiv.ofBijective _ (bij_prop_lem_34 e h_le_hyp_7376 wi)).prodCongr
        (Equiv.ofBijective _ (bij_prop_lem_34 e ha wi)))))
    have he : 0 ≤ e₁ := le_trans dist_nonneg (h_step_hyp_47996 A ((convex_measure_iff_lem_102 (E := A) (E' := X)).1 h_log_hyp_334).1)
    have h3 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 3 * Real.sqrt (Fintype.card σ) :=
      mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hT.1) _) (Real.sqrt_nonneg _)
    have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ 10 / (t : ℝ) := by positivity
    linarith
  · have polynomial_rings_eq_lem_774 : ∀ α, q α ≤ Q α := fun α => by
      have h1 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (le_trans (one_le_pow₀ (by norm_num)) hT.1)
      have : (q α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) (hQ α)
      exact_mod_cast this
    have polynomial_rings_lt_lem_106 : 0 < a := ha.1
    have h1 := core_arithmetic_prop_lem_936 (convex_measure_prop_lem_472 (convex_measure_eq_lem_6596 (convex_measure_eq_lem_4032 hle
      (Equiv.ofBijective _ (bij_prop_lem_34 e h_le_hyp_7376 wi))) (e.convex_measure_prop_lem_310 ha wi)) h_step_hyp_47996) 1 (e.convexMeasureDef_816 a wi)
    have hn2 : MatrixLinearExpansionNs (add (convex_measure_prop_lem_130 1 (e.convexMeasureDef_816 a wi) (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (Box (e.matrix_linear_prop_lem_860 a q))))
        (tensorLiouvilleDef_10 (e.ex a wi) (e.convex_measure_prop_lem_310 ha wi) Z))
        (convex_measure_prop_lem_130 1 (e.convexMeasureDef_816 a wi) (tensorLiouvilleDef_10 (e.ex a wi) (e.convex_measure_prop_lem_310 ha wi) Z)) 0 := by
      intro X _
      simp [add, convex_measure_prop_lem_130, mvpoly_poly_eq_lem_20, ConvexMeasureNs1988.convexMeasureDef_800, convex_measure_eq_lem_2438, convex_measure_eq_lem_5090]
    have h2 := convex_measure_prop_lem_1752 (convex_measure_prop_lem_6 (combinatorics_graph_prop_of_card_lem ha h_le_hyp_7376 matrix_linear_eq_lem_2406 hT hσ hw hwH h_le_hyp_10888 val_fld_2332 matrix_eq_zero_lem_168 h_step_hyp_30378 hQ h_step_hyp_55370 J' h_step_hyp_48312)
      (tensorLiouvilleDef_10 (e.ex a wi) (e.convex_measure_prop_lem_310 ha wi) Z)) hn2
    have h4 := CombinatoricsGraphNs524.combinatorics_graph_prop_of_log_card_lem_6 ha h_le_hyp_7376 matrix_linear_eq_lem_2406 hT hσ hQ h_step_hyp_55370 h_log_hyp_150 wi J' h_step_hyp_48312 (combinatorics_graph_eq_lem_1052 h1 h2)
    have h5 := core_arithmetic_prop_of_inj_bij_lem h4 h4.1 1 e.convexMeasureDef_64 e.convexMeasureDef_64 (fun u v => IsZmodZmodEqPred20 v u)
      (fun u => (zmod_eq_of_bij_lem_2 (Q := e.matrix_linear_prop_lem_860 a Q) u).1) (fun b c => by
        rw [CoreArithmeticStepNs4.core_arithmetic_eq_lem_12464, core_arithmetic_eq_lem_12202])
    have core_arithmetic_eq_lem_23628 := convex_measure_prop_lem_472 h5
      (core_arithmetic_prop_of_card_lem ha h_le_hyp_7376 matrix_linear_eq_lem_2406 hT hlo hσ hw hwH h_le_hyp_10888 val_fld_2332 matrix_eq_zero_lem_168 h_step_hyp_30378 hQ h_step_hyp_55370 J' h_step_hyp_48312)
    have h_dvd_hyp_98 := core_arithmetic_prop_lem_2772 (act' := IsZmodZmodEqPred20) (combinatorics_graph_eq_lem_1052 core_arithmetic_eq_lem_23628
      (combinatorics_graph_prop_of_card_lem_38 ha h_le_hyp_7376 matrix_linear_eq_lem_2406 hT hσ hw hwH h_le_hyp_10888 val_fld_2332 matrix_eq_zero_lem_168 h_step_hyp_30378 hQ h_step_hyp_55370 J' h_step_hyp_48312 Z))
      (fun b c => core_arithmetic_eq_lem_6524 e polynomial_rings_lt_lem_106 (fun π => polynomial_rings_eq_lem_774 _) b c)
    have h_eq_hyp_32 := core_arithmetic_prop_of_inj_bij_lem h_dvd_hyp_98 (fun c => zmod_eq_of_bij_lem_2 c) 1 e.polynomialRingsDef_204 e.polynomialRingsDef_204 (fun u v => IsZmodZmodEqPred20 v u)
      (fun u => (zmod_eq_of_bij_lem_2 (Q := e.matrix_linear_prop_lem_860 a Q) u).1) (fun b c => core_arithmetic_eq_lem_1458 e b c)
    have h_step_hyp_13094 := convex_measure_prop_lem_472 (convex_measure_prop_lem_1688 h_eq_hyp_32 1)
      (core_arithmetic_prop_of_card_lem_22 ha h_le_hyp_7376 matrix_linear_eq_lem_2406 hT hσ hw hwH h_le_hyp_10888 val_fld_2332 matrix_eq_zero_lem_168 h_step_hyp_30378 hQ h_step_hyp_55370 J' h_step_hyp_48312)
    refine polynomial_rings_prop_lem_1776 h_step_hyp_13094 ?_
    have h_eq_hyp_7360 := mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_3704 hT) (Real.sqrt_nonneg (Fintype.card σ : ℝ))
    have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ 10 / (t : ℝ) := by positivity
    nlinarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632
