module

public import Proofs.CoreArithmetic.ConvexMeasureNs2020ElementsCoreArithmeticLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart85
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2020
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs826 CoreArithmeticNs3666

variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem card_eq_lem_492 (x y : M.F) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι y) = (Fintype.card ι : ℝ≥0) • FilteredRingGrading.complex_analytic_eq_lem_698 x y := by
  refine FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => ?_
  rw [convex_measure_eq_lem_3978, convex_measure_eq_lem_3978, ← submodule_eq_lem_288, convex_measure_eq_lem_1920, card_eq_lem_550, ← convex_measure_eq_lem_1920, ← FilteredRingGrading.tendsto_eq_lem_66]
  simp

theorem card_eq_lem_128 (x : M.F) : (convexMeasureDef_772 ι x).schemes_curves_eq_lem_2 = (Fintype.card ι : ℝ≥0) • x.schemes_curves_eq_lem_2 := by
  simp only [FilteredRingGrading.schemes_curves_eq_lem_2, card_eq_lem_492]
  exact Measure.map_smul _ measurable_fst.aemeasurable

private theorem card_eq_lem_400 (x : M.F) : (convexMeasureDef_772 ι x).integrable_integral_eq_of_tendsto_lem = Fintype.card ι * x.integrable_integral_eq_of_tendsto_lem := by
  simp only [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, card_eq_lem_128, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_natCast]

theorem convex_measure_eq_lem_6242 (x y : M.F) : convexMeasureDef_772 ι (x ⊞₂ y) = convexMeasureDef_772 ι x ⊞₂ convexMeasureDef_772 ι y := by
  refine (FilteredRingGrading.convex_measure_eq_lem_494 (fun a b => ?_) ?_).symm
  · rw [convex_measure_eq_lem_3978, convex_measure_eq_lem_3978, convex_measure_eq_lem_3978, ← submodule_eq_lem_288]
    exact matrix_linear_le_lem_1692 (FilteredRingGrading.convex_measure_le_lem_2472 x y a b)
  · rw [card_eq_lem_400, card_eq_lem_400, card_eq_lem_400, FilteredRingGrading.convex_measure_eq_lem_1062, mul_add]

theorem convex_measure_eq_zero_lem_710 : convexMeasureDef_772 ι (0 : M.F) = 0 := by
  refine FilteredRingGrading.convex_measure_le_lem_124 dense_univ fun a _ => ?_
  rw [convex_measure_eq_lem_3978, FilteredRingGrading.convex_measure_ne_zero_lem_168, FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs <;> simp

theorem convex_measure_eq_lem_6978 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') : FilteredRingGrading.ConvexMeasureShiftNs (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι x') := by
  unfold FilteredRingGrading.ConvexMeasureShiftNs at *
  rw [← convex_measure_eq_lem_6242, h, convex_measure_eq_zero_lem_710]

theorem convex_measure_iff_lem_214 (x : M.F) : convexMeasureDef_772 Unit x = x :=
  FilteredRingGrading.convex_measure_le_lem_124 dense_univ fun a _ => by rw [convex_measure_eq_lem_3978, matrix_mem_lem_262]

theorem convex_measure_iff_lem_320 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') : ∃ E : Set M.toCoreArithmeticNs170.matrixLinearDef_1282,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι x') S ↔ ∀ e ∈ E, S.matrixLinearDef_58 e ≤ S := by
  refine ⟨{e | ∃ a, x.schemes_curves_eq_lem_2 {a} = 0 ∧ e * e = e ∧ matrixLinearDef_58 e ⊤ = x.step a ∧
    matrixLinearDef_58 (1 - e) ⊤ = x'.step (-a)}, fun ι _ S => ?_⟩
  rw [(convex_measure_eq_lem_6978 h).convex_measure_iff_lem_22]
  simp only [card_eq_lem_128, convex_measure_eq_lem_3978]
  constructor
  · rintro hS e ⟨a, ha, he, h1, h2⟩
    rw [matrix_linear_iff_lem_518 he, core_arithmetic_mem_lem_770, core_arithmetic_mem_lem_770 (1 - e), h1, h2]
    exact hS a (by simp [ha])
  · intro hS a ha
    by_cases h0 : x.schemes_curves_eq_lem_2 {a} = 0
    · obtain ⟨e, he, h1, h2⟩ := matrix_linear_eq_lem_374 (h.convex_measure_prop_lem_14 h0)
      have := (matrix_linear_iff_lem_518 he S).1 (hS e ⟨a, h0, he, h1, h2⟩)
      rwa [core_arithmetic_mem_lem_770, core_arithmetic_mem_lem_770 (1 - e), h1, h2] at this
    · have : IsEmpty ι := by simpa [h0, Fintype.card_eq_zero_iff] using ha
      refine Sub.ext fun y => ?_
      rw [show y = 0 from funext isEmptyElim]
      exact iff_of_true (zero_mem _) (zero_mem _)

theorem convex_measure_prop_of_matrix_lem_36 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι x') S) :
    FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 κ x) (convexMeasureDef_772 κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := convex_measure_iff_lem_320 h
  refine (hE κ _).2 fun e he => ?_
  rw [matrix_linear_eq_of_matrix_lem_478]
  exact matrix_le_lem_6 t ((hE ι S).1 hS e he)

theorem convex_measure_prop_of_matrix_lem_20 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 κ x) (convexMeasureDef_772 κ x') S) :
    FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι x') (S.tensorLiouvilleDef_10 t) := by
  obtain ⟨E, hE⟩ := convex_measure_iff_lem_320 h
  refine (hE ι _).2 fun e he => ?_
  have hS' := (hE κ S).1 hS e he
  rw [convex_measure_iff_lem]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := matrix_linear_iff_lem_84.1 hy
  rw [matrix_linear_iff_of_matrix_lem] at hz ⊢
  have hc : arithmeticAction _ t (fun i => e.1 (z i)) = fun k => e.1 (arithmeticAction _ t z k) := by
    funext k
    simp [matrix_sum_iff_lem_12, map_sum, map_smul]
  rw [hc]
  exact convex_measure_iff_lem.1 hS' (matrix_linear_iff_lem_84.2 ⟨_, hz, rfl⟩)

theorem convex_measure_prop_lem_70 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, FilteredRingGrading.ConvexMeasureShiftNs2 x x' U)
    {S : M.Sub ι} (hS : ConvexMeasureNs104 𝒰 ι S) : FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι x') S := by
  induction hS with
  | @gen U hU => rw [convex_measure_iff_lem_214, convex_measure_iff_lem_214]; exact h𝒰 U hU
  | bot ι => exact (convex_measure_eq_lem_6978 h).abs_subset_lem_22.1
  | inf _ _ ha hb => exact (convex_measure_eq_lem_6978 h).abs_subset_lem_22.2.2.2.1 ha hb
  | sup _ _ ha hb => exact (convex_measure_eq_lem_6978 h).abs_subset_lem_22.2.2.1 ha hb
  | map t _ ha => exact convex_measure_prop_of_matrix_lem_36 h t ha
  | comap t _ hb => exact convex_measure_prop_of_matrix_lem_20 h t hb

end PlacedTensorLiouville.ConvexMeasureNs2020
