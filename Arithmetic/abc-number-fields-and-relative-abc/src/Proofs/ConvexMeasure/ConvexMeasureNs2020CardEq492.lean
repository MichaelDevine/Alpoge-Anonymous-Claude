module

public import Proofs.CoreArithmetic.ConvexMeasureNs2020ElementsCoreArithmeticLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart40
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2020
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs826 CoreArithmeticNs3666

variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem card_eq_lem_492 (x y : M.F) : FilteredRingGrading.complex_analytic_eq_lem_698 (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι y) = (Fintype.card ι : ℝ≥0) • FilteredRingGrading.complex_analytic_eq_lem_698 x y :=
  FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [measureReal_nnreal_smul_apply, FilteredRingGrading.tendsto_eq_lem_66, convex_measure_eq_lem_3978, convex_measure_eq_lem_3978, ← submodule_eq_lem_288, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, card_eq_lem_550,
      NNReal.coe_natCast]

theorem card_eq_lem_128 (x : M.F) : (convexMeasureDef_772 ι x).schemes_curves_eq_lem_2 = (Fintype.card ι : ℝ≥0) • x.schemes_curves_eq_lem_2 := by
  rw [FilteredRingGrading.schemes_curves_eq_lem_2, card_eq_lem_492, Measure.map_smul _ (by fun_prop), FilteredRingGrading.schemes_curves_eq_lem_2]

theorem convex_measure_eq_lem_6242 (x y : M.F) : convexMeasureDef_772 ι (x ⊞₂ y) = convexMeasureDef_772 ι x ⊞₂ convexMeasureDef_772 ι y := by
  have law : (convexMeasureDef_772 ι (x ⊞₂ y)).schemes_curves_eq_lem_2 = (convexMeasureDef_772 ι x ⊞₂ convexMeasureDef_772 ι y).schemes_curves_eq_lem_2 := by
    rw [card_eq_lem_128, FilteredRingGrading.convex_measure_eq_zero_lem_898, FilteredRingGrading.convex_measure_eq_zero_lem_898, card_eq_lem_492, Measure.map_smul _ (by fun_prop)]
  ext1
  funext c
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 ?_ (by rw [← FilteredRingGrading.convex_measure_eq_lem_1800, ← FilteredRingGrading.convex_measure_eq_lem_1800, law])).symm
  refine FilteredRingGrading.convex_measure_le_lem_646 (fun a b => ?_) c
  rw [convex_measure_eq_lem_3978, convex_measure_eq_lem_3978, convex_measure_eq_lem_3978, ← submodule_eq_lem_288]
  exact matrix_linear_le_lem_1692 (FilteredRingGrading.convex_measure_le_lem_2472 x y a b)

theorem convex_measure_eq_zero_lem_710 : convexMeasureDef_772 ι (0 : M.F) = 0 := by
  ext1
  funext a
  rw [convex_measure_eq_lem_3978, FilteredRingGrading.convex_measure_ne_zero_lem_168, FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs
  exacts [matrix_linear_le_lem_1510, matrix_linear_eq_zero_lem_454]

theorem convex_measure_eq_lem_6978 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') : FilteredRingGrading.ConvexMeasureShiftNs (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι x') := by
  rw [FilteredRingGrading.ConvexMeasureShiftNs, ← convex_measure_eq_lem_6242, h, convex_measure_eq_zero_lem_710]

theorem convex_measure_iff_lem_214 (x : M.F) : convexMeasureDef_772 Unit x = x := FilteredRingGrading.ext (funext fun a => matrix_mem_lem_262 (x.step a))

theorem convex_measure_iff_lem_320 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') : ∃ E : Set M.toCoreArithmeticNs170.matrixLinearDef_1282,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι x') S ↔ ∀ e ∈ E, S.matrixLinearDef_58 e ≤ S := by
  choose e he h₁ h₂ using fun a (ha : x.schemes_curves_eq_lem_2 {a} = 0) => matrix_linear_eq_lem_374 (h.convex_measure_prop_lem_14 ha)
  have cut : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι) a ha,
      S.matrixLinearDef_58 (e a ha) ≤ S ↔ S = S ⊓ (convexMeasureDef_772 ι x).step a ⊔ S ⊓ (convexMeasureDef_772 ι x').step (-a) := fun ι _ S a ha => by
    rw [matrix_linear_iff_lem_518 (he a ha), core_arithmetic_mem_lem_770, core_arithmetic_mem_lem_770 (1 - e a ha), h₁, h₂, convex_measure_eq_lem_3978, convex_measure_eq_lem_3978]
  refine ⟨{f | ∃ a ha, e a ha = f}, fun ι _ S => ((convex_measure_eq_lem_6978 h).convex_measure_iff_lem_22 S).trans ⟨?_, fun hS a ha => ?_⟩⟩
  · rintro hS _ ⟨a, ha, rfl⟩
    exact (cut ι S a ha).2 (hS a (by rw [card_eq_lem_128, Measure.smul_apply, ha, _root_.smul_zero]))
  · obtain _ | _ := isEmpty_or_nonempty ι
    · exact Subtype.ext (Subsingleton.elim _ _)
    · rw [card_eq_lem_128, Measure.smul_apply, smul_eq_zero] at ha
      have atom := ha.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      exact (cut ι S a atom).1 (hS _ ⟨a, atom, rfl⟩)

theorem convex_measure_prop_of_matrix_lem_36 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι x') S) : FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 κ x) (convexMeasureDef_772 κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := convex_measure_iff_lem_320 h
  refine (hE κ _).2 fun e he => ?_
  rw [matrix_linear_eq_of_matrix_lem_478]
  exact Sub.matrix_le_lem_6 t ((hE ι S).1 hS e he)

theorem convex_measure_prop_of_matrix_lem_20 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 κ x) (convexMeasureDef_772 κ x') S) : FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι x') (S.tensorLiouvilleDef_10 t) := by
  obtain ⟨E, hE⟩ := convex_measure_iff_lem_320 h
  refine (hE ι _).2 fun e he => ?_
  rw [← matrix_iff_lem_18, ← matrix_linear_eq_of_matrix_lem_478]
  exact (core_arithmetic_le_lem_2282 e (matrix_le_lem_4 t S)).trans ((hE κ S).1 hS e he)

theorem convex_measure_prop_lem_70 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, FilteredRingGrading.ConvexMeasureShiftNs2 x x' U)
    {S : M.Sub ι} (hS : ConvexMeasureNs104 𝒰 ι S) : FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι x') S := by
  induction hS with
  | gen hU => rw [convex_measure_iff_lem_214, convex_measure_iff_lem_214]; exact h𝒰 _ hU
  | bot => exact (convex_measure_eq_lem_6978 h).abs_subset_lem_22.1
  | inf _ _ a b => exact (convex_measure_eq_lem_6978 h).abs_subset_lem_22.2.2.2.1 a b
  | sup _ _ a b => exact (convex_measure_eq_lem_6978 h).abs_subset_lem_22.2.2.1 a b
  | map t _ a => exact convex_measure_prop_of_matrix_lem_36 h t a
  | comap t _ a => exact convex_measure_prop_of_matrix_lem_20 h t a

end PlacedTensorLiouville.ConvexMeasureNs2020
