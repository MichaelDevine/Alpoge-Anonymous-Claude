module

public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs530DisjointCardAbs
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs398

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2240 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {r : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] {q₁ m : ℕ}
    [NeZero q₁] [NeZero m] (X : Fin (r + 1) × ν → towerBound → convexMeasureDef_696 w.D q₁) (T : towerBound → Fin (r + 1) × ν → convexMeasureDef_696 w.D m)
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o x => X x o) T)) {S : ℝ} (hH : H (mvpoly_poly_eq_lem_28 (fun o x => X x o) T) ≤ S ^ 2) (B : WittSubspaceNs122)
    (j : Fin (r + 1)) (hB : B.Is (mvpoly_poly_eq_lem_28 T fun o (x : {x : Fin (r + 1) × ν // x.1 < j}) => X x o)) :
    norm_integral_eq_of_measurable_lem (B.top w.W) ^ 2 ≤ S ^ 2 := by
  rw [hB.top, convex_measure_eq_lem_5852 hB.core_arithmetic_eq_lem_236]
  refine (AnalyticZeroFree.log_card_sum_le_lem_20 hB.core_arithmetic_eq_lem_236).trans ?_
  have hsurj : Function.Surjective (fun p : (Fin (r + 1) × ν → convexMeasureDef_696 w.D q₁) ×
      (Fin (r + 1) × ν → convexMeasureDef_696 w.D m) =>
      (p.2, fun x : {x : Fin (r + 1) × ν // x.1 < j} => p.1 x.1)) := by
    rintro ⟨t, g⟩
    refine ⟨(fun x => if hx : x.1 < j then g ⟨x, hx⟩ else 0, t), Prod.ext rfl (funext fun x => ?_)⟩
    exact dif_pos x.2
  have hc := Fintype.card_le_of_surjective _ hsurj
  calc Real.log (Fintype.card ((Fin (r + 1) × ν → convexMeasureDef_696 w.D m) ×
        ({x : Fin (r + 1) × ν // x.1 < j} → convexMeasureDef_696 w.D q₁)))
      ≤ Real.log (Fintype.card ((Fin (r + 1) × ν → convexMeasureDef_696 w.D q₁) ×
        (Fin (r + 1) × ν → convexMeasureDef_696 w.D m))) :=
        Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
    _ = H (mvpoly_poly_eq_lem_28 (fun o x => X x o) T) := (MatrixLinearNs1134.H hU).symm
    _ ≤ S ^ 2 := hH

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs398
