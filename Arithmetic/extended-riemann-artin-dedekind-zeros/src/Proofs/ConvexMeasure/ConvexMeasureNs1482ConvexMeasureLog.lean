module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart108
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

theorem convex_measure_prop_of_log_card_lem_10 (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {g : σ → ℕ → ℝ → ℝ≥0} {CoreArithmeticNs1070 : ℝ} (h_le_hyp_4398 : 1 ≤ CoreArithmeticNs1070) (h_le_hyp_10760 : CoreArithmeticNs1070 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hgp : ∀ α, sumIntegralDef sc.n (p α) (p α) ≤ CoreArithmeticNs1070 ^ 2) (hgg : ∀ α, sumIntegralDef sc.n (g α) (g α) ≤ CoreArithmeticNs1070 ^ 2)
    (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (h : ArtinGaloisMemNs2 sc p y lo U δ)
    (hy : ∀ X : towerBound → ∀ α, ZMod (q α), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_hyp_59788 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p α)) (h_step_hyp_11926 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (g α))
    {ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (g α)} (hζ : ∀ α, AbsZmodStruct2 (ζ α)) {X : towerBound → ∀ α, ZMod (q α)} (hX : MatrixLinearNs1134 X) :
    ∑ α, sumIntegralDef sc.n (p α) (g α) - 10 * (δ + convexMeasureDef_656 sc) * Fintype.card σ * CoreArithmeticNs1070 ≤
      tensorLiouvilleDef_126 (y.Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X) := by
  classical
  have hle := h Q hQ hQl h_step_hyp_59788
  have key := convex_measure_prop_of_card_zmod_lem_58 hT hσ h_le_hyp_4398 h_le_hyp_10760 hgp hgg h_step_hyp_59788 y hy hle hQ h_step_hyp_55370 h_step_hyp_11926 hζ hX
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have he : tendstoDef sc 1 ≤ convexMeasureDef_656 sc := by
    unfold convexMeasureDef_656 tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hc0 : 0 ≤ convexMeasureDef_656 sc := by
    unfold convexMeasureDef_656 tendstoDef
    exact Real.rpow_nonneg (by linarith) _
  have matrix_linear_eq_zero_lem_1192 : tendstoDef sc 1 ≤ 10 * convexMeasureDef_656 sc * CoreArithmeticNs1070 := by nlinarith
  have hcard : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h2 : tendstoDef sc 1 * Fintype.card σ ≤ 10 * convexMeasureDef_656 sc * CoreArithmeticNs1070 * Fintype.card σ :=
    mul_le_mul_of_nonneg_right matrix_linear_eq_zero_lem_1192 hcard
  nlinarith

theorem convex_measure_prop_of_card_sum_lem_6 (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {CoreArithmeticNs1070 : ℝ} (h_le_hyp_4398 : 1 ≤ CoreArithmeticNs1070) (h_le_hyp_10760 : CoreArithmeticNs1070 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hgp : ∀ α, sumIntegralDef sc.n (p α) (p α) ≤ CoreArithmeticNs1070 ^ 2)
    (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (h : ArtinGaloisMemNs2 sc p y lo U δ)
    (hy : ∀ X : towerBound → ∀ α, ZMod (q α), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {e₀ : ℝ} (he₀ : 0 ≤ e₀) (h_le_hyp_6262 : e₀ ≤ sc.T ^ (1 / 4 : ℝ))
    (hn : ∀ X : towerBound → ∀ α, ZMod (q α), MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem (y.Y X) ≤ √(∑ α, sumIntegralDef sc.n (p α) (p α)) + e₀)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_hyp_59788 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p α)) {ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (p α)} (hζ : ∀ α, AbsZmodStruct2 (ζ α)) :
    MatrixLinearExpansionNs y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
      √(2 * e₀ * √(∑ α, sumIntegralDef sc.n (p α) (p α)) + e₀ ^ 2 + Fintype.card σ / sc.T +
        20 * (δ + convexMeasureDef_656 sc) * Fintype.card σ * CoreArithmeticNs1070) := by
  classical
  intro X hX
  have hip := convex_measure_prop_of_log_card_lem_10 hT hσ h_le_hyp_4398 h_le_hyp_10760 hgp hgp y h hy hQ hQl h_step_hyp_55370 h_step_hyp_59788 h_step_hyp_59788 hζ hX
  have h_card_eq_hyp_30 := (convex_measure_iff_lem_316 (E := fun α ω => X ω α)).1 hX
  have mZ : ∀ α, (ζ α).Y (fun o => X o α) ∈ absDef_476 w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (h_card_eq_hyp_30.1 α), (ζ α).mean _ (h_card_eq_hyp_30.1 α)⟩
  have P : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X) ^ 2 =
      ∑ α, norm_integral_eq_of_measurable_lem ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266]
    simp only [← convex_measure_eq_zero_lem_266]
    exact ConvexMeasureNs1524.sum_eq_lem_1202 h_card_eq_hyp_30.2 mZ mZ
  have artin_galois_eq_lem_548 : ∀ α, norm_integral_eq_of_measurable_lem ((ζ α).Y fun o => X o α) ^ 2 ≤ sumIntegralDef sc.n (p α) (p α) + 1 / sc.T :=
    fun α => by linarith [(abs_le.1 ((hζ α).finrank_abs_zmod_eq_lem _ (h_card_eq_hyp_30.1 α))).2]
  have hsum : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X) ^ 2 ≤
      ∑ α, sumIntegralDef sc.n (p α) (p α) + Fintype.card σ / sc.T := by
    rw [P]
    refine (Finset.sum_le_sum fun α _ => artin_galois_eq_lem_548 α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h_ne_zero_hyp_1506 : 0 ≤ ∑ α, sumIntegralDef sc.n (p α) (p α) := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  set G := ∑ α, sumIntegralDef sc.n (p α) (p α) with hG
  have hs : √G ^ 2 = G := Real.sq_sqrt h_ne_zero_hyp_1506
  have hs0 : 0 ≤ √G := Real.sqrt_nonneg G
  have hny := hn X hX
  have hy0 := convex_measure_eq_zero_lem_728 (y.Y X)
  have h_le_hyp_15308 : norm_integral_eq_of_measurable_lem (y.Y X) ^ 2 ≤ G + 2 * e₀ * √G + e₀ ^ 2 := by nlinarith
  have hd := abs_le_lem_16 (y.Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X)
  have has_deriv_eq_lem_62 : dist (y.Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X) ^ 2 ≤
      2 * e₀ * √G + e₀ ^ 2 + Fintype.card σ / sc.T +
        20 * (δ + convexMeasureDef_656 sc) * Fintype.card σ * CoreArithmeticNs1070 := by
    rw [hd]
    linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt has_deriv_eq_lem_62)

end ArtinDedekindLSeries.ConvexMeasureNs1482
