module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs838
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

theorem convex_measure_exists_lem_366 {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (h : n ≤ n') : ConvexMeasureNs1910 n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem convex_measure_eq_lem_1500 (x y : ℝ≥0) :
    ((x : ℝ) - ((min x ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_min, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem convex_measure_eq_lem_4214 (x y : ℝ≥0) :
    ((y : ℝ) - ((max y ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_max, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem convex_measure_eq_lem_448 {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X] {x x' z : X} {g : ℝ} (h₁ : dist x z ^ 2 = g / 2)
    (h₂ : dist x' z ^ 2 = g / 2) (h₃ : 2 * g ≤ dist x x' ^ 2) : mid x x' = z := by
  have core_arithmetic_mem_lem_832 := convex_measure_le_lem_3406 x x' z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm z x, dist_comm z x', h₁, h₂] at core_arithmetic_mem_lem_832
  have hsq : dist z (polynomial_rings_eq_lem_2166 x x' (1 / 2)) ^ 2 ≤ 0 := by nlinarith
  have h0 : dist z (polynomial_rings_eq_lem_2166 x x' (1 / 2)) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

theorem convex_measure_eq_of_zmod_lem_610 {a a' c c' : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (ha' : ConvexMeasureNs1910 n a') (hc : ConvexMeasureNs1910 n c)
    (hc' : ConvexMeasureNs1910 n c') {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    dist (primeZmodDef_20 S n a E₁ ⊞₂ primeZmodDef_20 S n c E₂) (primeZmodDef_20 S n a' E₁ ⊞₂ primeZmodDef_20 S n c' E₂) ^ 2 =
      finrankSubmoduleLogDef p n a a' + finrankSubmoduleLogDef p n c c' := by
  have h₁ : MatrixLinearNs1134 E₁ := hE.computable_eq_lem_10
  have h₂ : MatrixLinearNs1134 E₂ := hE.snd
  have f₁ := S.abs_prop_lem_10 (n := n) h₁
  have f₂ := S.abs_prop_lem_10 (n := n) h₂
  have m₁ := abs_mem_lem_258 S (E := E₁) ha
  have m₁' := abs_mem_lem_258 S (E := E₁) ha'
  have m₂ := abs_mem_lem_258 S (E := E₂) hc
  have m₂' := abs_mem_lem_258 S (E := E₂) hc'
  obtain ⟨d, -, -⟩ := convex_measure_eq_lem_7626 (MatrixLinearNs1134.mvpoly_poly_val_le_lem hE) (f₁.2 _ m₁).1 (f₁.2 _ m₁').1 (f₁.2 _ (f₁.1.box _ m₁ _ m₁')).1
    (f₁.2 _ m₁).2 (f₁.2 _ m₁').2 (f₂.2 _ m₂).2 (f₂.2 _ m₂').2
  rw [d, convex_measure_eq_lem_4504 S ha ha' h₁, convex_measure_eq_lem_4504 S hc hc' h₂]

end AnalyticZeroFree.Cone.ConvexMeasureNs838
