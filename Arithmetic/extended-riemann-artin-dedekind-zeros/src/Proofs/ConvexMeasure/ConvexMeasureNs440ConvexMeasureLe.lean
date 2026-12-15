module

public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68
public import Proofs.ConvexMeasure.MatrixLinearNs370SumMem1968Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs440

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem convex_measure_le_lem_3818 (l : Fin (convexMeasureDef_68 β r + 1)) : convexMeasureDef_380 β r l ≤ 1 := by
  unfold convexMeasureDef_380 convexMeasureDef_276
  rcases Nat.eq_zero_or_pos (convexMeasureDef_68 β r + 2 * r) with h | h
  · rw [h, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (show convexMeasureDef_68 β r - (l : ℕ) + r ≤ convexMeasureDef_68 β r + 2 * r by omega)

theorem convex_measure_prop_of_zmod_lem_190 {Q : ℕ} [NeZero Q] (F : Φ × Fin (r + 1) → ConvexMeasureNs1988 w (ZMod Q))
    (X : towerBound → ArtinGaloisNs1314 Φ β r → ZMod Q) (hX : MatrixLinearNs1134 X) :
    (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 F)).Y X =
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun x : ArtinGaloisNs1314 Φ β r => ConvexMeasureNs1988.smul (convexMeasureDef_380 β r x.2) (F x.1)).Y X := by
  classical
  obtain ⟨hU, hI⟩ := (convex_measure_iff_lem_316 (E := fun x o => X o x)).1 hX
  obtain ⟨ℒ, h_step_hyp_57356, hsub, -, -⟩ := sum_mem_lem_1968 hI
    (𝒦 := fun x => {y | ∃ a b : ℝ≥0, y = a • (F x.1).Y (fun o => X o x) ⊞₂ b • (0 : w.A.M.F)})
    (fun x => abs_exists_lem_396 _ _) (by
      rintro x y ⟨a, b, rfl⟩
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, convex_measure_eq_lem_2852]
      exact ⟨ConvexMeasureConeNs14.smul (convex_measure_eq_lem_3976 ((F x.1).mean _ (hU x))) a,
        (closed_abs_eq_lem_2 _).1.smul a _ ((F x.1).fix _ (hU x))⟩)
  have hu : ∀ x : ArtinGaloisNs1314 Φ β r, convexMeasureDef_380 β r x.2 • (F x.1).Y (fun o => X o x) ∈ ℒ := fun x =>
    hsub x ⟨convexMeasureDef_380 β r x.2, 0, by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, convex_measure_eq_lem_2852]⟩
  show core_arithmetic_prop_lem_1546 Finset.univ (fun l => convexMeasureDef_380 β r l • core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => X o (α, l)) =
    core_arithmetic_prop_lem_1546 Finset.univ fun x : ArtinGaloisNs1314 Φ β r => convexMeasureDef_380 β r x.2 • (F x.1).Y fun o => X o x
  rw [core_arithmetic_eq_lem_7622 h_step_hyp_57356 _ hu]
  exact convex_measure_eq_lem_5068 fun l _ => AnalyticZeroFree.convex_measure_eq_lem_336 _ _ _

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs440
