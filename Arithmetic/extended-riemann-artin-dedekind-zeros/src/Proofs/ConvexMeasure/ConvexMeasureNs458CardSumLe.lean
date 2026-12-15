module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs458

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem card_sum_le_of_zmod_lem_2 {q : ℕ} [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, ZmodLogZmodStruct w sc q (a x))
    (hζ : ∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x)) (X : towerBound → σ → ZMod q) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988).Y X) ^ 2 ≤
      ∑ x, sumIntegralDef sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
  have hX' : MatrixLinearNs1134 fun o (x : σ) => (fun x o => X o x) x o := hX
  obtain ⟨hu, hI⟩ := convex_measure_iff_lem_316.1 hX'
  have hreg := (IsMvpolyPolyEqPred34 (A := w.A) hI (x := fun x => (ζ x).Y fun o => X o x)
    (y := fun x => (ζ x).Y fun o => X o x) (fun x => ⟨(ζ x).mean _ (hu x), (ζ x).fix _ (hu x)⟩)
    (fun x => ⟨(ζ x).mean _ (hu x), (ζ x).fix _ (hu x)⟩)).2.1
  have hY : (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988).Y X = core_arithmetic_prop_lem_1546 Finset.univ fun x => (ζ x).Y fun o => X o x := rfl
  rw [hY, hreg]
  have hc : (Fintype.card σ : ℝ) / sc.T = ∑ _x : σ, 1 / sc.T := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  rw [hc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := (hζ x).finrank_abs_zmod_eq_lem _ (hu x)
  linarith [le_abs_self (norm_integral_eq_of_measurable_lem ((ζ x).Y fun o => X o x) ^ 2 - sumIntegralDef sc.n (a x) (a x))]

theorem card_sum_le_lem_146 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q q' : ℕ} [NeZero q]
    [NeZero q'] {a : ArtinGaloisNs1314 Φ β r → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, ZmodLogZmodStruct w sc q (a x)) (hζ : ∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x))
    (v : Node2) (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q') (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 v q' (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)).Y Z) ^ 2 ≤
      ∑ x, sumIntegralDef sc.n (a x) (a x) + (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) / sc.T := by
  set S := ∑ x, sumIntegralDef sc.n (a x) (a x) + (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) / sc.T
  set ρ : ℝ≥0 := (convexMeasureDef_276 β r : ℝ≥0)
  set Y := ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988
  have hS : 0 ≤ S := by
    have hpos : ∀ X : towerBound → ArtinGaloisNs1314 Φ β r → ZMod q, MatrixLinearNs1134 X → 0 ≤ S := fun X hX =>
      le_trans (sq_nonneg _) (card_sum_le_of_zmod_lem_2 ζ hζ X hX)
    by_cases h : ∃ X : towerBound → ArtinGaloisNs1314 Φ β r → ZMod q, MatrixLinearNs1134 X
    · obtain ⟨X, hX⟩ := h
      exact hpos X hX
    · have hsum : 0 ≤ ∑ x, sumIntegralDef sc.n (a x) (a x) := Finset.sum_nonneg fun x _ => by
        unfold sumIntegralDef
        refine Finset.sum_nonneg fun m _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
        have : (0 : ℝ) < μ := hμ
        positivity
      have hT : 0 ≤ (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) / sc.T := by
        have := sc.artin_galois_le_lem_1846
        positivity
      linarith
  have hF : coreArithmeticDef_414 (ConvexMeasureNs1988.smul ρ Y) ≤ ρ * Real.sqrt S := by
    unfold coreArithmeticDef_414
    split_ifs with h
    · change norm_integral_eq_of_measurable_lem (ρ • Y.Y h.choose) ≤ _
      rw [convex_measure_eq_lem_6884]
      refine mul_le_mul_of_nonneg_left ?_ ρ.2
      rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
      exact Real.sqrt_le_sqrt (card_sum_le_of_zmod_lem_2 ζ hζ _ h.choose_spec)
    · positivity
  have hE : norm_integral_eq_of_measurable_lem ((CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => q') v (2 * r : ℝ≥0) (ConvexMeasureNs1988.smul ρ Y)).Y Z) ≤ ρ * Real.sqrt S := by
    rw [← matrix_linear_exists_lem_1344 _ Z IsConvexMeasureExistsPred82]
    exact (CoreArithmeticNs32.convex_measure_le_of_zmod_lem_44 _ _ _).trans hF
  have hL : norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 v q' Y).Y Z) ≤ Real.sqrt S := by
    change norm_integral_eq_of_measurable_lem (ρ⁻¹ • _) ≤ _
    rw [convex_measure_eq_lem_6884]
    by_cases hρ : ρ = 0
    · rw [hρ]
      simp
    · calc ((ρ⁻¹ : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem ((CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => q') v (2 * r : ℝ≥0) (ConvexMeasureNs1988.smul ρ Y)).Y Z)
          ≤ ((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ * Real.sqrt S) := mul_le_mul_of_nonneg_left hE (ρ⁻¹).2
        _ = Real.sqrt S := by
          rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  calc norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 v q' Y).Y Z) ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hL 2
    _ = S := Real.sq_sqrt hS

theorem convex_measure_le_lem_1142 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : 1 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 := by
  have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h0 : (0 : ℝ) ≤ sc.T := by linarith
  unfold ConvexMeasureNs1482.tendstoDef
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem convex_measure_eq_of_card_lem : ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {q artinGaloisDef_686 : ℕ} [NeZero q] [NeZero artinGaloisDef_686] {a : ArtinGaloisNs1314 Φ β r → ℕ → ℝ → ℝ≥0},
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ ζ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q (a x), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x)) →
      ∀ (v : Node2) (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686), MatrixLinearNs1134 Z →
        norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 v artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)).Y Z) ^ 2 ≤
          ∑ x, AnalyticZeroFree.sumIntegralDef sc.n (a x) (a x) + C * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := by
  refine ⟨1, ?_⟩
  intro w sc β r Φ _ _ q artinGaloisDef_686 _ _ a hT _ ζ hζ v Z IsConvexMeasureExistsPred82
  have h := card_sum_le_lem_146 ζ hζ v Z IsConvexMeasureExistsPred82
  have hc : (0 : ℝ) ≤ (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := Nat.cast_nonneg _
  have he : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) / sc.T ≤ 1 * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := by
    rw [div_eq_mul_one_div, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (convex_measure_le_lem_1142 hT) hc
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs458
