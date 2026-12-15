module
public import Proofs.ArtinGalois.ArtinGaloisNs3140MatrixLinearNs708
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem polynomial_rings_exists_lem_518 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (q : Option ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z : ι, towerBound → convexMeasureDef_696 E.w.D (q (some z))) (hX : E.IsArtinGaloisPropPred54 X) :
    ∃ X' : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z), E.IsArtinGaloisPropPred54 X' ∧ ∀ z, X' (some z) = X z := by
  have IsConvexMeasureExistsPred82 : Loc (fun o (z : ι) => X z o) := hX.1
  obtain ⟨W, hW, val_fld_454⟩ := sum_eq_zero_of_submodule_card_lem (convexMeasureDef_696 E.w.D (q none)) IsConvexMeasureExistsPred82
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 W (fun o (z : ι) => X z o)) := convex_measure_iff_lem_102.2 ⟨hW, hX, val_fld_454⟩
  have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_18170 (Equiv.piOptionEquivProd (β := fun z => convexMeasureDef_696 E.w.D (q z))).symm
  exact ⟨fun z o => (Equiv.piOptionEquivProd (β := fun z => convexMeasureDef_696 E.w.D (q z))).symm (W o, fun z => X z o) z,
    h, fun z => rfl⟩

theorem artin_galois_ne_lem_136 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)) (hX : E.IsArtinGaloisPropPred54 X) (x : ι) :
    E.IsArtinGaloisPropPred54 (fun z : {z // z ≠ x} => X z.1) := by
  have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.piEquivPiSubtypeProd (fun z => z ≠ x) (fun z => convexMeasureDef_696 E.w.D (q z)))
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun o (z : {z // z ≠ x}) => X z.1 o)
    (E' := fun o (z : {z // ¬ z ≠ x}) => X z.1 o) h

theorem artin_galois_prop_lem_2878 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)) : E.IsArtinGaloisPropPred54 X := by
  refine ⟨⟨∅, fun _ _ _ => funext fun i => isEmptyElim i⟩, fun c => ?_⟩
  have hc : ∀ ω : towerBound, (fun i => X i ω) = c := fun ω => funext fun i => isEmptyElim i
  simp [card_abs_prod_le_lem, hc]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140

end
