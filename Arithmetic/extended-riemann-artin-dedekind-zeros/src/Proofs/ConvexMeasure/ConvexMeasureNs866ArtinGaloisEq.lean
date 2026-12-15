module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1706CoreArithmeticMemPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs866

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace ConvexMeasureNs902

theorem artin_galois_eq_zero_lem_874 (g : convexMeasureDef_312) (x y : w.A.M.F) : dist (g • x) (g • y) = dist x y := by
  have hn : ∀ z : w.A.M.F, norm_integral_eq_of_measurable_lem (g • z) ^ 2 = norm_integral_eq_of_measurable_lem z ^ 2 := fun z => by
    rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_3466]
  have hsq : dist (g • x) (g • y) ^ 2 = dist x y ^ 2 := by
    rw [CoreArithmeticNs3666.abs_le_lem_16, CoreArithmeticNs3666.abs_le_lem_16, hn, hn, convex_measure_eq_lem_3466]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h

theorem convex_measure_eq_lem_3726 {Γ : Type} [Fintype Γ] (y y' : ConvexMeasureNs1988 w Γ) (X X' : towerBound → Γ) (hX : MatrixLinearNs1134 X) (hX' : MatrixLinearNs1134 X') :
    dist (y.Y X) (y'.Y X) = dist (y.Y X') (y'.Y X') := by
  obtain ⟨g, hg⟩ := ConvexMeasureNs1308.deriv_norm_le_lem_12 hX hX'
  rw [← hg, ← y.eqv g X hX, ← y'.eqv g X hX, artin_galois_eq_zero_lem_874]

theorem combinatorics_graph_eq_lem_3424 {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y
  cases y'
  cases h
  rfl

theorem convex_measure_le_lem_1608 (x : w.A.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

end ConvexMeasureNs902

open ConvexMeasureNs902 in
theorem convex_measure_le_lem_4348 {Θ Φ : Type} [Fintype Θ] [Fintype Φ] {y₁ y₂ h_step_hyp_13088 y₂' : ConvexMeasureNs1988 w (Θ × Φ)} {ε s : ℝ}
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (h₁ : MatrixLinearExpansionNs (ideal_exists_lem 1 Prod.fst Prod.snd y₁) h_step_hyp_13088 ε)
    (h₂ : MatrixLinearExpansionNs (ideal_exists_lem 1 Prod.fst Prod.snd y₂) y₂' ε) {Y : towerBound → Θ × Φ} (hY : MatrixLinearNs1134 Y)
    (hd : dist (y₁.Y Y) (y₂.Y Y) ^ 2 ≤ dist (h_step_hyp_13088.Y Y) (y₂'.Y Y) ^ 2 + s) :
    dist ((ideal_exists_lem 2 Prod.fst Prod.snd (add y₁ y₂)).Y Y) ((add h_step_hyp_13088 y₂').Y Y) ^ 2 ≤
      s + 4 * ε * √(dist (h_step_hyp_13088.Y Y) (y₂'.Y Y) ^ 2 + s) + 4 * ε ^ 2 := by
  set D := dist (y₁.Y Y) (y₂.Y Y) with hD
  set D' := dist (h_step_hyp_13088.Y Y) (y₂'.Y Y) with hD'
  set m : ConvexMeasureNs1988 w (Θ × Φ) := (add y₁ y₂).smul (1 / 2) with hm
  have hmid : ∀ X : towerBound → Θ × Φ, m.Y X = PlacedTensorLiouville.CoreArithmeticNs176.mid (y₁.Y X) (y₂.Y X) := fun X => by
    rw [CoreArithmeticNs3666.convex_measure_le_lem_1232]
    rfl
  have h_step_hyp_3742 : MatrixLinearExpansionNs m y₁ (D / 2) := fun X hX => by
    rw [hmid, dist_comm]
    unfold PlacedTensorLiouville.CoreArithmeticNs176.mid
    rw [PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706.convex_measure_mem_lem_296 _ _ PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706.abelian_heights_iff_lem_62, convex_measure_eq_lem_3726 y₁ y₂ X Y hX hY]
    first | (rw [← hD]; linarith) | linarith
  have h_step_hyp_39586 : MatrixLinearExpansionNs m y₂ (D / 2) := fun X hX => by
    rw [hmid]
    unfold PlacedTensorLiouville.CoreArithmeticNs176.mid
    rw [PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706.convex_measure_eq_lem_434 _ _ PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706.abelian_heights_iff_lem_62, convex_measure_eq_lem_3726 y₁ y₂ X Y hX hY]
    first | (rw [← hD]; linarith) | linarith
  set p := (ideal_exists_lem 1 Prod.fst Prod.snd m).Y Y with hp
  have ha : dist p (h_step_hyp_13088.Y Y) ≤ D / 2 + ε :=
    (dist_triangle _ _ _).trans (add_le_add (MatrixLinearExpansionNs.ideal_exists_lem 1 Prod.fst Prod.snd h_step_hyp_3742 Y hY) (h₁ Y hY))
  have hb : dist p (y₂'.Y Y) ≤ D / 2 + ε :=
    (dist_triangle _ _ _).trans (add_le_add (MatrixLinearExpansionNs.ideal_exists_lem 1 Prod.fst Prod.snd h_step_hyp_39586 Y hY) (h₂ Y hY))
  have core_arithmetic_mem_lem_832 := PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706.tendsto_le_lem_12 (h_step_hyp_13088.Y Y) (y₂'.Y Y) p
  have hD0 : 0 ≤ D := dist_nonneg
  have hDs : D ≤ √(D' ^ 2 + s) := Real.le_sqrt_of_sq_le hd
  have sumDef_588 : m.smul 2 = add y₁ y₂ := combinatorics_graph_eq_lem_3424 (funext fun X => convex_measure_le_lem_1608 _)
  have hleft : (ideal_exists_lem 2 Prod.fst Prod.snd (add y₁ y₂)).Y Y = (2 : ℝ≥0) • p := by
    rw [← sumDef_588, hp, ← convex_measure_eq_lem_4534 1 2 (by norm_num) Prod.fst Prod.snd m Y hY, mul_one]
  have hright : (add h_step_hyp_13088 y₂').Y Y = (2 : ℝ≥0) • PlacedTensorLiouville.CoreArithmeticNs176.mid (h_step_hyp_13088.Y Y) (y₂'.Y Y) := by
    rw [CoreArithmeticNs3666.convex_measure_le_lem_1232, convex_measure_le_lem_1608]
    rfl
  rw [hleft, hright, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have ha0 : 0 ≤ dist p (h_step_hyp_13088.Y Y) := dist_nonneg
  have polynomial_rings_eq_lem_496 : 0 ≤ dist p (y₂'.Y Y) := dist_nonneg
  have hsa : dist p (h_step_hyp_13088.Y Y) ^ 2 ≤ (D / 2 + ε) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have finrank_le_lem_260 : dist p (y₂'.Y Y) ^ 2 ≤ (D / 2 + ε) ^ 2 := pow_le_pow_left₀ polynomial_rings_eq_lem_496 hb 2
  have h_le_hyp_4326 : ε * D ≤ ε * √(D' ^ 2 + s) := mul_le_mul_of_nonneg_left hDs hε
  push_cast
  nlinarith [core_arithmetic_mem_lem_832, hsa, finrank_le_lem_260, hd, h_le_hyp_4326]

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs866
