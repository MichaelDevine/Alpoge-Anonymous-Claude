module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists12
public import Proofs.CoreArithmetic.MatrixLinearNs370AbsSumMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem convex_measure_prop_lem_578 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {R D o : ℝ} (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs982 y R o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.range, hd⟩

private theorem inj_eq_lem_320 {σ Pl h_step_hyp_49496 : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) : Function.Injective e.up := by
  intro π π' h
  have h' := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
  exact h'.1

private theorem card_le_lem_796 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {q : σ → ℕ} (v : ℤ) {X : towerBound → Box q} (hX : Loc X) {z : ℝ} (hz : 1 ≤ z) :
    H (fun o => e.convexMeasureDef_556 v (X o)) ≤ (Fintype.card σ : ℝ) * z := by
  have hloc : Loc (fun o => e.convexMeasureDef_556 v (X o)) := Loc.comp hX (e.convexMeasureDef_556 v)
  have h1 := AnalyticZeroFree.log_card_sum_le_lem_20 hloc
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  have hc : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective _ (inj_eq_lem_320 e)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ z := by linarith [Real.log_two_lt_d9]
  have h_ne_zero_hyp_608 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm : (Fintype.card Pl : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ Fintype.card σ * z := by
    push_cast
    exact mul_le_mul hc polynomial_rings_mem_of_mvpoly_poly_lem_170 h_ne_zero_hyp_608 (Nat.cast_nonneg _)
  linarith

theorem log_sqrt_card_prop_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {y : ConvexMeasureNs1988 w (Box q)} {R D o z S S₁ h_step_hyp_30626 : ℝ}
    (v : ℤ) (hr : PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626) (hq : ∀ α, Real.log (q α) ≤ z) (hz : 1 ≤ z)
    (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hR : R ≤ S₁ / 2) (hD : D ≤ S / 10 ^ 10) (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (e.IsLogNeZeroPred v y) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (D + S₁ ^ 6 * Real.log S)
      (o + 3 * h_step_hyp_30626) := by
  have h_eq_hyp_32 : (10 : ℝ) ^ 9 = 1000000000 := by norm_num
  have hS₁ : (1000000000 : ℝ) ≤ S₁ := h_eq_hyp_32 ▸ hr.prop_fld_2148
  have hS : (100 : ℝ) ≤ S := hr.prop_fld_1016
  have h_le_hyp_12680 : 0 < S₁ := by linarith
  have prop_fld_1244 : 0 < h_step_hyp_30626 := lt_of_lt_of_le (by positivity) hr.prop_fld_1112
  have h_log_hyp_372 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have val_fld_5668 : 1 ≤ Real.log S₁ := by
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ S₁ by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  have hc := convex_measure_prop_lem_496 (e.core_arithmetic_prop_lem_1088 v) h
  have hD' : D ≤ S / 10 ^ 9 := by
    have : S / 10 ^ 10 ≤ S / 10 ^ 9 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
    linarith
  have h_le_hyp_9930 : D ≤ D + S₁ ^ 6 * Real.log S := le_add_of_nonneg_right (by positivity)
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have : IsEmpty Pl := ⟨fun π => hσ.false (e.up π)⟩
    have key : ∀ X : towerBound → Box q, (e.IsLogNeZeroPred v y).Y X = (tensorLiouvilleDef_10 (e.wittSubspaceDef_454 v) (e.core_arithmetic_prop_lem_1088 v) y).Y X := by
      intro X
      have hconst : (fun o => e.convexMeasureDef_556 v (X o)) = fun _ => (fun π => isEmptyElim π : Pl → Fin 2) := by
        funext o π
        exact isEmptyElim π
      show (tensorLiouvilleDef_10 (e.wittSubspaceDef_454 v) (e.core_arithmetic_prop_lem_1088 v) y).Y X ⊞₂
          (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => e.convexMeasureDef_556 v (X o)) = _
      rw [hconst, convex_measure_eq_zero_lem_312, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852]
    have h0 : WittSubspaceNs42 (e.IsLogNeZeroPred v y) R D o := by
      intro X hX
      rw [key X]
      exact hc X hX
    refine witt_subspace_prop_lem_1006 h0 ?_ h_le_hyp_9930 (by linarith)
    have : 0 ≤ 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
    linarith
  ·
    set N := Real.sqrt (Fintype.card σ * z) with h_step_hyp_57466
    have hcard : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have h_norm_le_hyp_160 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
    have hN1 : 1 ≤ N := by
      rw [h_step_hyp_57466, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt h_norm_le_hyp_160
    have h_sqrt_le_hyp_16 : N ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by linarith)
    have h_le_hyp_12420 : N ≤ S₁ := by nlinarith
    have hH : ∀ X : towerBound → Box q, MatrixLinearNs1134 X → H (fun o => e.convexMeasureDef_556 v (X o)) ≤ N ^ 2 := by
      intro X hX
      rw [h_sqrt_le_hyp_16]
      exact card_le_lem_796 e v hX.1 hz
    have ha := log_prop_lem_42 hr 1 (by simp; linarith) (e.convexMeasureDef_556 v) (σ := N) hN1 h_le_hyp_12420 hH (by linarith) hD' hc
    have hl : Real.log (N / h_step_hyp_30626) ≤ 2 * Real.log S₁ := by
      have h_le_hyp_1950 : 0 < N := by linarith
      have h1 : N / h_step_hyp_30626 ≤ N * S₁ := by
        have := div_le_div_of_nonneg_left h_le_hyp_1950.le (by positivity : (0 : ℝ) < 1 / S₁) hr.prop_fld_1112
        simpa [div_div_eq_mul_div] using this
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul h_le_hyp_1950.ne' h_le_hyp_12680.ne'] at h2
      have h3 := Real.log_le_log h_le_hyp_1950 h_le_hyp_12420
      linarith
    refine witt_subspace_prop_lem_1006 ha ?_ le_rfl (by norm_num)
    simp only [NNReal.coe_one, mul_one]
    have val_fld_4070 : 0 ≤ N := by linarith
    have e1 : 20 * N * (1 + Real.log (N / h_step_hyp_30626)) ≤ 20 * N * (1 + 2 * Real.log S₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

private theorem log_sqrt_card_le_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [DecidableEq Pl] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {q : σ → ℕ} (v : ℤ) {X : towerBound → Box q} (hX : Loc X)
    (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ∃ u : w.A.M.F, ConvexMeasureExactNs u (60 * Real.sqrt (Fintype.card σ) * Real.log sc.T) ∧
      dist u ((1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_556 v (X o)) ≤ 1 / sc.T := by
  have val_fld_2864 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) val_fld_2864
  have val_fld_5822 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_2864
  have val_fld_5668 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := by
      have h_step_hyp_48100 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
      have : Real.exp 1 ≤ (10 : ℝ) ^ 5000 :=
        (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h_step_hyp_48100
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have : IsEmpty Pl := ⟨fun π => hσ.false (e.up π)⟩
    have hconst : (fun o => e.convexMeasureDef_556 v (X o)) = fun _ => (fun π => isEmptyElim π : Pl → Fin 2) := by
      funext o π
      exact isEmptyElim π
    refine ⟨0, ((IsRat.mvpoly_poly_eq_lem_20 w.witt_subspace_eq_of_mvpoly_poly_lem_350).range).mono (by positivity), ?_⟩
    rw [hconst, convex_measure_eq_zero_lem_312, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, dist_self]
    positivity
  · set N := Real.sqrt (Fintype.card σ) with h_step_hyp_57466
    have hcard : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have hN1 : 1 ≤ N := by
      rw [h_step_hyp_57466, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hcard
    have h_sqrt_le_hyp_16 : N ^ 2 = Fintype.card σ := Real.sq_sqrt (by linarith)
    have hH : H (fun o => e.convexMeasureDef_556 v (X o)) ≤ N ^ 2 := by
      rw [h_sqrt_le_hyp_16]
      simpa using card_le_lem_796 e v hX (le_refl (1 : ℝ))
    have hloc : Loc (fun o => e.convexMeasureDef_556 v (X o)) := Loc.comp hX (e.convexMeasureDef_556 v)
    obtain ⟨y, hy, h_step_hyp_37684, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 hloc hN1 (δ := 1 / sc.T) (by positivity)
      (by rw [div_le_one h_lt_hyp_1728]; exact val_fld_5822) hH
    refine ⟨(1 : ℝ≥0) • y, ?_, ?_⟩
    · refine (hy.range.smul 1).mono ?_
      simp only [NNReal.coe_one, one_mul]
      have h_le_hyp_1950 : 0 < N := by linarith
      have h_log_le_hyp_632 : 2 * Real.log N ≤ Real.log sc.T / 1000 := by
        have h1 : Real.log (N ^ 2) ≤ Real.log (sc.T ^ (1 / 1000 : ℝ)) :=
          Real.log_le_log (by positivity) (h_sqrt_le_hyp_16 ▸ hM)
        rw [Real.log_pow, Real.log_rpow h_lt_hyp_1728] at h1
        push_cast at h1
        linarith
      have log_height_le_lem_26 : N / (1 / sc.T) = N * sc.T := by field_simp
      rw [log_height_le_lem_26, Real.log_mul h_le_hyp_1950.ne' h_lt_hyp_1728.ne']
      have h_ne_zero_hyp_96 : 0 ≤ Real.log N := Real.log_nonneg hN1
      nlinarith
    · rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      simpa using h_step_hyp_37684

theorem log_sqrt_card_eq_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (st α)) (hζ : ∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) (v : ℤ) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    (hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    WittSubspaceNs982 (e.IsLogNeZeroPred v (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))
      (sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1) ((Fintype.card σ + 3) / sc.T) := by
  intro X hX
  have hX' : MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 v (X o) := convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 v) X hX
  have hc : ∀ α, MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 v (X o) α := fun α =>
    ((convex_measure_iff_lem_316 (E := fun α o => e.wittSubspaceDef_454 v (X o) α)).1 hX').1 α
  have hap := fun α => (hζ α).approx _ (hc α)
  choose u hu hd using hap
  obtain ⟨p, hp, hpd⟩ := log_sqrt_card_le_lem (w := w) e v hX.1 hT hM
  have hU : ConvexMeasureExactNs (core_arithmetic_prop_lem_1546 Finset.univ u) (∑ _α : σ, sc.G) :=
    sum_mem_lem_336 (r := fun x (a : ℝ) => ConvexMeasureExactNs x a) (IsRat.mvpoly_poly_eq_lem_20 w.witt_subspace_eq_of_mvpoly_poly_lem_350).range (fun _ _ _ _ hx hy => hx.box hy)
      (fun i _ => (hu i).range)
  have prop_fld_1338 : dist (core_arithmetic_prop_lem_1546 Finset.univ u) (core_arithmetic_prop_lem_1546 Finset.univ fun α => (ζ α).Y fun o => e.wittSubspaceDef_454 v (X o) α) ≤
      ∑ _α : σ, 1 / sc.T :=
    (sum_le_lem_206 _ _ _).trans (Finset.sum_le_sum fun α _ => hd α)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hU prop_fld_1338
  refine ⟨PlacedTensorLiouville.CoreArithmeticNs3666.box (core_arithmetic_prop_lem_1546 Finset.univ u) p, ?_, ?_⟩
  · refine (hU.box hp).mono ?_
    nlinarith [Real.sqrt_nonneg (Fintype.card σ)]
  · show dist _ (PlacedTensorLiouville.CoreArithmeticNs3666.box (core_arithmetic_prop_lem_1546 Finset.univ fun α => (ζ α).Y fun o => e.wittSubspaceDef_454 v (X o) α)
      ((1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_556 v (X o))) ≤ _
    refine (dist_triangle _ (PlacedTensorLiouville.CoreArithmeticNs3666.box (core_arithmetic_prop_lem_1546 Finset.univ u)
      ((1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_556 v (X o))) _).trans ?_
    have h1 := PlacedTensorLiouville.Heights.convex_measure_le_lem_4240 (core_arithmetic_prop_lem_1546 Finset.univ u) p
      ((1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_556 v (X o))
    have h2 := PlacedTensorLiouville.Heights.convex_measure_le_lem_4240 ((1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_556 v (X o))
      (core_arithmetic_prop_lem_1546 Finset.univ u) (core_arithmetic_prop_lem_1546 Finset.univ fun α => (ζ α).Y fun o => e.wittSubspaceDef_454 v (X o) α)
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5090 _ (core_arithmetic_prop_lem_1546 Finset.univ u), PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5090 _ (core_arithmetic_prop_lem_1546 Finset.univ _)] at h2
    have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
    have : (Fintype.card σ : ℝ) * (1 / sc.T) + 1 / sc.T ≤ (Fintype.card σ + 3) / sc.T := by
      have he : (Fintype.card σ : ℝ) * (1 / sc.T) + 1 / sc.T = (Fintype.card σ + 1) / sc.T := by ring
      rw [he]
      exact div_le_div_of_nonneg_right (by linarith) h_lt_hyp_1728.le
    linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200
