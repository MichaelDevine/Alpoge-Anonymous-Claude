module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart58

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_eq_lem_3840 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.convexMeasureDef_4 (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun i => c.convexMeasureDef_4 (u i) := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => simp [c.convex_measure_eq_zero_lem_332]
  | cons x l ih => simp [List.map_cons, List.foldr_cons, c.convex_measure_eq_lem_510, ih]

namespace CombinatoricsGraphNs232
variable (w : CombinatoricsGraphNs232) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem convex_measure_eq_of_zmod_lem_514 (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) :
    w.ideal_mem_of_mvpoly_poly_lem P n a E = (w.core P).convexMeasureDef_4 (Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P hP) n a fun o α => E α o) := by
  unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem Cone.ideal_mem_of_mvpoly_poly_lem
  rw [convex_measure_eq_lem_3840]
  congr 1
  funext α
  simp only [CombinatoricsGraphNs232.cone_2, dif_pos hP]

theorem convex_measure_eq_zero_of_zmod_lem_16 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ConvexMeasureNs1910 n (a α)) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)}
    (hE : MatrixLinearNs1134 fun o α => E α o) : (w.ideal_mem_of_mvpoly_poly_lem P n a E).integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [convex_measure_eq_of_zmod_lem_514 w P hP, ((w.core P).convex_measure_eq_lem_6380 _).2]
  exact ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem ((Cone.convex_measure_eq_lem_2708 (w.sys P hP) ha).coreArithmeticDef_824 _ hE)

theorem log_card_le_lem_150 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ConvexMeasureNs1910 n (a α)) {ϱ : ℝ≥0}
    (h : ∀ α, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ), a α 0 μ ≤ ϱ) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)}
    (hE : MatrixLinearNs1134 fun o α => E α o) :
    norm_integral_eq_of_measurable_lem (w.ideal_mem_of_mvpoly_poly_lem P n a E) ≤ ϱ * Real.sqrt (Fintype.card σ * n * Real.log P) := by
  rw [convex_measure_eq_of_zmod_lem_514 w P hP, ((w.core P).convex_measure_eq_lem_6734 _ 0).2]
  exact Cone.log_card_le_lem_150 (w.sys P hP) ha h hE

theorem integrable_integral_le_of_zmod_lem {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ConvexMeasureNs1910 n (a α)) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)}
    (hE : MatrixLinearNs1134 fun o α => E α o) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (w.ideal_mem_of_mvpoly_poly_lem P n a E).schemes_curves_eq_lem_2 ∧
      ∫ t, t ^ (2 * k) ∂(w.ideal_mem_of_mvpoly_poly_lem P n a E).schemes_curves_eq_lem_2 ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * norm_integral_eq_of_measurable_lem (w.ideal_mem_of_mvpoly_poly_lem P n a E) ^ (2 * k) := by
  rw [convex_measure_eq_of_zmod_lem_514 w P hP, ((w.core P).convex_measure_eq_lem_6380 _).1, ((w.core P).convex_measure_eq_lem_6734 _ 0).2]
  exact Cone.convex_measure_eq_lem_4126 (w.sys P hP) ha hE k

theorem zmod_eq_lem_790 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ConvexMeasureNs1910 n (a α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ), a α (m + i) μ ≤ a γ m μ) (β : (ZMod ((P : ℕ) ^ n))ˣ)
    (χ : ZMod ((P : ℕ) ^ n)) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o) :
    w.ideal_mem_of_mvpoly_poly_lem P n a (Function.update E α fun o => β * E α o + ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ (i : ℕ) * χ * E γ o) =
      w.ideal_mem_of_mvpoly_poly_lem P n a E := by
  rw [convex_measure_eq_of_zmod_lem_514 w P hP, convex_measure_eq_of_zmod_lem_514 w P hP, ← Cone.zmod_eq_lem_790 (w.sys P hP) ha hαγ i h β χ hE]
  congr 2
  funext o β'
  by_cases hb : β' = α
  · subst hb
    simp
  · simp [Function.update_of_ne hb]

theorem sum_eq_lem_2412 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ConvexMeasureNs1910 n (a α)) (hb : ∀ α, ConvexMeasureNs1910 n (b α))
    {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o) :
    dist (w.ideal_mem_of_mvpoly_poly_lem P n a E) (w.ideal_mem_of_mvpoly_poly_lem P n b E) ^ 2 = ∑ α, Cone.finrankSubmoduleLogDef (P : ℕ) n (a α) (b α) := by
  rw [convex_measure_eq_of_zmod_lem_514 w P hP, convex_measure_eq_of_zmod_lem_514 w P hP, (w.core P).convex_measure_eq_lem_1636.dist_eq]
  exact Cone.sum_eq_lem_2412 (w.sys P hP) ha hb hE
end CombinatoricsGraphNs232

end AnalyticZeroFree
