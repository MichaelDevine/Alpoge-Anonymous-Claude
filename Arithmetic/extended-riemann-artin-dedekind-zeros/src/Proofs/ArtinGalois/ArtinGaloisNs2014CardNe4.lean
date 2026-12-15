module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.CombinatoricsGraph.FieldSumExists184

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2014
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs36

variable {D : Type} [Fintype D] [DecidableEq D]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L}

theorem card_ne_lem_4 {q : ℕ} [NeZero q] (X : towerBound → convexMeasureDef_696 w.D q) {Δ : Type} [Fintype Δ] (Z : towerBound → Δ)
    (hXZ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Z)) (inf_place_fld_8 : Δ → 𝓞 L) {ArtinGaloisNs2372 : ℕ} (hB : ∀ δ, coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (inf_place_fld_8 δ) ≤ ArtinGaloisNs2372) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (w.zmodDef_188 1 X (inf_place_fld_8 ∘ Z)) Z) ∧
      card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (w.zmodDef_188 1 X (inf_place_fld_8 ∘ Z)) o ≠ w.artinGaloisDef_1058 1 X o + inf_place_fld_8 (Z o)) ≤ Fintype.card w.D * ArtinGaloisNs2372 / q := by
  obtain ⟨hX, IsConvexMeasureExistsPred82, h_step_hyp_41826⟩ := convex_measure_iff_lem_102.mp hXZ
  have hs := Indep.wittSubspaceDef_454 hX h_step_hyp_41826 fun δ => Equiv.addRight (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) q (inf_place_fld_8 δ))
  refine ⟨convex_measure_iff_lem_102.mpr ⟨hs.1, IsConvexMeasureExistsPred82, hs.2⟩, ?_⟩
  exact card_ne_lem_10 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) hX (t := fun o => inf_place_fld_8 (Z o))
    (h_step_hyp_41826.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X) fun _ _ h => congrArg inf_place_fld_8 h) fun o => hB (Z o)

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2014

end
