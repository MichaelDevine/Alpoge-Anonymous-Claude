module

public import Proofs.ConvexMeasure.ConvexMeasureNs1734ConvexMeasureLog
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.CoreArithmeticNs2200CardLe892
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureInj
public import Proofs.CoreArithmetic.CoreArithmeticNs440CoreArithmeticEq
public import Proofs.ConvexMeasure.CombinatoricsGraphPairNsActionConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure578
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs2154ConvexMeasure376
public import Proofs.ConvexMeasure.ConvexMeasureNs1118ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart7
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart10
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs598

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem sqrt_abs_le_lem_8 (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
  rcases le_or_gt 0 x with h | h
  · rw [Real.sq_sqrt h]
  · rw [Real.sqrt_eq_zero'.mpr h.le]
    nlinarith

theorem sqrt_le_lem_2 {x z r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (h : x ^ 2 ≤ z + r ^ 2) :
    x ≤ Real.sqrt z + r := by
  have h0 := Real.sqrt_nonneg z
  have h1 := sqrt_abs_le_lem_8 z
  rw [← Real.sqrt_sq hx, ← Real.sqrt_sq (add_nonneg h0 hr)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h0 hr])

theorem sqrt_le_lem_134 {x y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) (h : x ≤ y ^ 2 + r ^ 2) :
    Real.sqrt x ≤ y + r := by
  rw [← Real.sqrt_sq (add_nonneg hy hr)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hy hr])

theorem convex_measure_le_lem_2176 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (x y : w.A.M.F) : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem y + dist x y := by
  show dist x 0 ≤ dist y 0 + dist x y
  linarith [dist_triangle x y 0, dist_comm x y]

theorem convex_measure_prop_lem_1114 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {R o o' : ℝ} (h : WittSubspaceNs982 y R o)
    (ho : o ≤ o') : WittSubspaceNs982 y R o' := fun X hX => by
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu, hd.trans ho⟩

theorem card_abs_le_of_zmod_lem_6 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ]
    {AbelianHeightsNs490 : σ → ℕ} [∀ α, NeZero (AbelianHeightsNs490 α)] {p' : σ → ℕ → ℝ → ℝ≥0} {ζ : ∀ α, ZmodLogZmodStruct w sc (AbelianHeightsNs490 α) (p' α)}
    (hζ : ∀ α, AbsZmodStruct2 (ζ α)) {E : towerBound → ∀ α, ZMod (AbelianHeightsNs490 α)} (hE : MatrixLinearNs1134 E) :
    |norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y E) ^ 2 - ∑ α, sumIntegralDef sc.n (p' α) (p' α)| ≤
      Fintype.card σ * (1 / sc.T) := by
  have hDs := (convex_measure_iff_lem_316 (E := fun α o => E o α)).1 hE
  have mZ : ∀ α, (ζ α).Y (fun o => E o α) ∈ absDef_476 w.A (fun o => E o α) :=
    fun α => ⟨(ζ α).toConvexMeasureNs1988.fix _ (hDs.1 α), (ζ α).toConvexMeasureNs1988.mean _ (hDs.1 α)⟩
  have hZ2 : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y E) ^ 2 = ∑ α, norm_integral_eq_of_measurable_lem ((ζ α).Y fun o => E o α) ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266]
    simp only [← convex_measure_eq_zero_lem_266]
    exact ConvexMeasureNs1524.sum_eq_lem_1202 hDs.2 mZ mZ
  rw [hZ2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ => (hζ α).finrank_abs_zmod_eq_lem _ (hDs.1 α)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem convex_measure_le_lem_1592 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {a : ℕ} (ha : a ≤ 2) (q : σ → ℕ) (α : σ) : e.matrix_linear_prop_lem_860 a q α ≤ 2 * q α := by
  unfold CombinatoricsGraphPairNs.matrix_linear_prop_lem_860
  split
  · split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact (Nat.div_le_self _ _).trans (by omega)
  · omega

theorem card_le_lem_278 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [Fintype Pl] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) :
    2 * (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
  have h := Fintype.card_le_of_injective (fun p : Pl × Fin 2 => e (Sum.inl p))
    (fun p p' h => Sum.inl_injective (e.injective h))
  rw [Fintype.card_prod, Fintype.card_fin] at h
  have h' : 2 * Fintype.card Pl ≤ Fintype.card σ := by omega
  exact_mod_cast h'

theorem convex_measure_le_lem_138 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : 100 * sc.T ^ (-(1 / 2 : ℝ)) ≤ o₁ sc := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_eq_hyp_7790 : (10 : ℝ) ^ 8 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_le_hyp_11280 : (100 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have h' : ((10 : ℝ) ^ 8) ^ (1 / 4 : ℝ) = 100 := by
      rw [show ((10 : ℝ) ^ 8) = (100 : ℝ) ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h']
    exact Real.rpow_le_rpow (by positivity) h_eq_hyp_7790 (by norm_num)
  have hsplit : sc.T ^ (-(1 / 4 : ℝ)) = sc.T ^ (1 / 4 : ℝ) * sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add val_fld_2864]
    norm_num
  have matrix_linear_eq_lem_5150 : sc.T ^ (-(1 / 4 : ℝ)) ≤ o₁ sc := by
    unfold o₁ ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hpos : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

theorem sqrt_le_of_log_lem_2 {J ϖ : ℝ} (matrix_eq_zero_lem_168 : 4 ≤ J) (hϖ : ϖ ^ 2 = 10 * Real.log J / J) (h_ne_zero_hyp_1776 : 0 ≤ ϖ) :
    ϖ ≤ 2 * Real.sqrt ϖ := by
  have hl := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < J)
  have h1 : ϖ ^ 2 ≤ 10 := by
    rw [hϖ, div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : ϖ ≤ 4 := by nlinarith
  have hs := Real.sq_sqrt h_ne_zero_hyp_1776
  have hs0 := Real.sqrt_nonneg ϖ
  have det_eq_lem_132 : Real.sqrt ϖ ≤ 2 := by nlinarith
  nlinarith

theorem sqrt_le_lem_180 {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h1 : 1 ≤ Real.sqrt x := by rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hx
  calc Real.sqrt x = Real.sqrt x * 1 := (mul_one _).symm
    _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = x := Real.mul_self_sqrt (by linarith)

theorem convex_measure_prop_of_card_lem_20 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {σ Pl h_step_hyp_49496 : Type} [Fintype σ]
    [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    {D R o ε h_step_hyp_30626 : ℝ} (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (ht : sc.T ≤ (t : ℝ))
    (h_le_hyp_13224 : (1 : ℝ) ≤ Fintype.card σ) (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hδr : h_step_hyp_30626 ≤ (sc.T)⁻¹)
    (s : AbelianHeightsNs16 w sc h η (convexMeasureDef_650 A f) q D R o ε) (X₀ : towerBound → Box q) (h_step_hyp_40824 : MatrixLinearNs1134 X₀) (hasDerivDef_8 : Fin k → w.A.M.F)
    (h_diff_hyp_86 : ∀ v, dist (hasDerivDef_8 v) (t • (e.IsLogNeZeroPred (ν v) s.y).Y X₀) ≤ t * (o + 3 * h_step_hyp_30626) + 4) (v : Fin k) :
    norm_integral_eq_of_measurable_lem (hasDerivDef_8 v) ≤ t * (Real.sqrt (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_650 A f))) +
      (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)) := by
  have hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hH.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by linarith
  have h_step_hyp_40234 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt h_le_hyp_13224
  have h_sqrt_hyp_16 : Real.sqrt (Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt (by positivity)
  set s2 : ℝ := sc.T ^ (-(1 / 2 : ℝ)) with det_eq_lem_132
  have h_le_hyp_12886 : 0 ≤ s2 := by positivity
  have h_step_hyp_11604 : s2 ^ 2 = sc.T⁻¹ := by
    rw [det_eq_lem_132, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num [Real.rpow_neg_one]
  have h_le_hyp_11280 : 100 * s2 ≤ o₁ sc := convex_measure_le_lem_138 hT
  have h_le_hyp_7190 : 0 ≤ o₁ sc := by unfold o₁ ConvexMeasureNs1482.tendstoDef; positivity
  have habs : 300 * sc.T⁻¹ ≤ o₁ sc := convex_measure_le_lem_338 hT le_rfl
  have h_step_hyp_8450 : (t : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ val_fld_2864 ht
  have h_ne_hyp_304 : (t : ℝ) * (t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ matrix_linear_exists_lem_1318.ne'
  have h_sqrt_hyp_50 : Real.sqrt (Fintype.card Pl : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [card_le_lem_278 e, (Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)])
  have h_le_hyp_7788 : PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_650 A f)) =
      ∑ α, sumIntegralDef sc.n ((convexMeasureDef_650 A f α).convex_measure_eq_lem_2594 h η) ((convexMeasureDef_650 A f α).convex_measure_eq_lem_2594 h η) := rfl
  have h_step_hyp_20094 : ∀ X : towerBound → Box q, MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y X) ≤
      Real.sqrt (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_650 A f))) + Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    intro X hX
    have h1 := (abs_le.1 (ConvexMeasureNs598.card_abs_le_of_zmod_lem_6 s.good hX)).2
    apply ConvexMeasureNs598.sqrt_le_lem_2 (convex_measure_eq_zero_lem_728 _) (by positivity)
    rw [mul_pow, h_sqrt_hyp_16, h_step_hyp_11604, h_le_hyp_7788]
    have : (Fintype.card σ : ℝ) * (1 / sc.T) = Fintype.card σ * sc.T⁻¹ := by ring
    linarith
  have hX' : MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 (ν v) (X₀ o) := convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 (ν v)) X₀ h_step_hyp_40824
  have h_step_hyp_45158 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_556 (ν v) (X₀ o)) ≤
      Real.sqrt (Fintype.card Pl : ℝ) * ϖ := by
    have h_step_hyp_52250 : Loc (fun o => e.convexMeasureDef_556 (ν v) (X₀ o)) := h_step_hyp_40824.1.comp (e.convexMeasureDef_556 (ν v))
    have hsq := convex_measure_eq_lem_5852 (W := w.A.toConvexMeasureNs210) h_step_hyp_52250
    have abs_sum_le_lem_246 : (0 : ℤ) ≤ ν v := by have := (hH.nodes v).1; omega
    have h_lt_hyp_1960 := e.log_card_le_lem_130 abs_sum_le_lem_246 (hH.nodes v).2 hH.combinatorics_graph_le_lem_480 X₀ h_step_hyp_40824 hH.abelian_heights_eq_lem_3072
    rw [← hH.val_fld_5384] at h_lt_hyp_1960
    have h0 := convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_556 (ν v) (X₀ o))
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq hH.prop_fld_518, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [hsq]
    exact h_lt_hyp_1960
  have hL : norm_integral_eq_of_measurable_lem ((e.IsLogNeZeroPred (ν v) s.y).Y X₀) ≤
      norm_integral_eq_of_measurable_lem (s.y.Y fun o => e.wittSubspaceDef_454 (ν v) (X₀ o)) + Real.sqrt (Fintype.card Pl : ℝ) * ϖ := by
    change norm_integral_eq_of_measurable_lem (s.y.Y (fun o => e.wittSubspaceDef_454 (ν v) (X₀ o)) ⊞₂
      (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_556 (ν v) (X₀ o)) ≤ _
    refine (ConvexMeasureNs1308.convex_measure_le_lem_1508 _ _).trans ?_
    rw [convex_measure_eq_lem_6884]
    simp only [NNReal.coe_one, one_mul]
    linarith
  have hN := ConvexMeasureNs598.convex_measure_le_lem_2176 (s.y.Y fun o => e.wittSubspaceDef_454 (ν v) (X₀ o))
    ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y fun o => e.wittSubspaceDef_454 (ν v) (X₀ o))
  have h_step_hyp_47996 := s.sum_ne_zero_of_abs_lem _ hX'
  have hpi := h_step_hyp_20094 _ hX'
  have hz := ConvexMeasureNs598.convex_measure_le_lem_2176 (hasDerivDef_8 v) (t • (e.IsLogNeZeroPred (ν v) s.y).Y X₀)
  rw [convex_measure_eq_lem_6884] at hz
  have h_step_hyp_58054 := h_diff_hyp_86 v
  have h_eq_hyp_1260 := convex_measure_eq_zero_lem_728 ((e.IsLogNeZeroPred (ν v) s.y).Y X₀)
  have hbound : norm_integral_eq_of_measurable_lem ((e.IsLogNeZeroPred (ν v) s.y).Y X₀) ≤
      Real.sqrt (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_650 A f))) + Real.sqrt (Fintype.card σ : ℝ) * s2 +
        ε * Real.sqrt (Fintype.card σ : ℝ) + Real.sqrt (Fintype.card σ : ℝ) * ϖ := by
    have := mul_le_mul_of_nonneg_right h_sqrt_hyp_50 hH.prop_fld_518
    linarith
  have h_eq_hyp_322 : Real.sqrt (Fintype.card σ : ℝ) * s2 + o + 3 * h_step_hyp_30626 + 4 * (t : ℝ)⁻¹ ≤
      o₁ sc * Real.sqrt (Fintype.card σ : ℝ) := by
    have e1 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ Real.sqrt (Fintype.card σ : ℝ) * (o₁ sc / 100) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have e2 : o₁ sc ≤ o₁ sc * Real.sqrt (Fintype.card σ : ℝ) := le_mul_of_one_le_right h_le_hyp_7190 h_step_hyp_40234
    have matrix_linear_eq_lem_9940 : o ≤ s2 := ho
    linarith
  have h_step_hyp_49006 : 0 ≤ ϖ * Real.sqrt (Fintype.card σ : ℝ) := mul_nonneg hH.prop_fld_518 (Real.sqrt_nonneg _)
  have core_arithmetic_eq_lem_1284 := mul_le_mul_of_nonneg_left hbound matrix_linear_exists_lem_1318.le
  have polynomial_rings_eq_lem_2624 := mul_le_mul_of_nonneg_left h_eq_hyp_322 matrix_linear_exists_lem_1318.le
  have polynomial_rings_le_lem_24 : (t : ℝ) * (ϖ * Real.sqrt (Fintype.card σ : ℝ)) ≥ 0 := mul_nonneg matrix_linear_exists_lem_1318.le h_step_hyp_49006
  have h4 : (t : ℝ) * (4 * (t : ℝ)⁻¹) = 4 := by rw [mul_left_comm, h_ne_hyp_304, mul_one]
  linarith only [hz, h_step_hyp_58054, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624, polynomial_rings_le_lem_24, h4]


end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs598
