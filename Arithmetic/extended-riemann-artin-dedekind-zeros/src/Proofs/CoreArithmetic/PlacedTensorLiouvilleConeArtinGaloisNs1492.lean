module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666

section Cone
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {J : Type*} {x x' : J → X}

private def ArtinGaloisNs1492 (x x' : J → X) (z : X) : Prop := ∀ j, ConvexMeasureNs1122 (x j) (x' j) z

private def cone_2 (x x' : J → X) : Set X :=
  {y | ∃ y', y ⊞₂ y' = 0 ∧ ArtinGaloisNs1492 x x' y ∧ ArtinGaloisNs1492 x x' y' ∧ ∀ z, ArtinGaloisNs1492 x x' z → ConvexMeasureNs1122 y y' z}

private theorem core_arithmetic_prop_lem_684 (matrix_linear_eq_lem_3368 : ∀ j, x j ⊞₂ x' j = 0) : CoreArithmeticNs488 (cone_2 x x') where
  zero := ⟨0, convex_measure_eq_lem_2852 0, fun _ => convex_measure_eq_zero_lem_1000 _ _, fun _ => convex_measure_eq_zero_lem_1000 _ _, fun z _ => by simp [ConvexMeasureNs1122]⟩
  smul c _ := fun ⟨a', o, matrixLinearDef_800, ka', hp⟩ => ⟨c • a', convex_measure_eq_zero_lem_706 o c, fun j => (matrixLinearDef_800 j).smul c,
    fun j => (ka' j).smul c, fun z hz => (hp z hz).abs_eq_lem_10 c⟩
  box a := by
    rintro ⟨a', o, matrixLinearDef_800, ka', hp⟩ b ⟨b', o', coreArithmeticDef_352, kb', hq⟩
    obtain ⟨e, coreArithmeticDef_1500⟩ := convex_measure_eq_zero_lem_826 o' o (hq a matrixLinearDef_800) (hq a' ka')
    exact ⟨a' ⊞₂ b', e, fun j => ConvexMeasureNs1122.box (matrix_linear_eq_lem_3368 j) (matrixLinearDef_800 j) (coreArithmeticDef_352 j),
      fun j => ConvexMeasureNs1122.box (matrix_linear_eq_lem_3368 j) (ka' j) (kb' j), fun z hz => coreArithmeticDef_1500 z (hq z hz) (hp z hz)⟩
  add a ha b := by
    rintro ⟨b', o, -, -, hq⟩ z hz
    exact ConvexMeasureNs1122.convex_measure_le_lem_3684 o (hq a ha.choose_spec.2.1) (hq z hz.choose_spec.2.1)

end Cone

theorem CoreArithmeticNs3666.core_arithmetic_mem_lem_1008 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]
    {J : Type*} {x x' : J → X} (matrix_linear_eq_lem_3368 : ∀ j, x j ⊞₂ x' j = 0)
    (par : ∀ i j, ConvexMeasureNs1122 (x i) (x' i) (x j) ∧ ConvexMeasureNs1122 (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, CoreArithmeticNs488 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, ConvexMeasureNs1122 (x j) (x' j) y :=
  ⟨cone_2 x x', core_arithmetic_prop_lem_684 matrix_linear_eq_lem_3368,
    fun j => ⟨⟨x' j, matrix_linear_eq_lem_3368 j, fun i => (par i j).1, fun i => (par i j).2, fun _ hz => hz j⟩,
      ⟨x j, (convex_measure_eq_lem_5090 _ _).trans (matrix_linear_eq_lem_3368 j), fun i => (par i j).2, fun i => (par i j).1,
        fun _ hz => (hz j).symm⟩⟩,
    fun j _ hy => hy.choose_spec.2.1 j⟩

theorem FilteredRingGrading.ConvexMeasureNs1104.core_arithmetic_mem_lem_708 {L : Type*} [CoreArithmeticExtendNs4 L] {J : Type} {x x' : J → FilteredRingGrading L}
    (h : FilteredRingGrading.ConvexMeasureNs1104 x x') :
    ∃ 𝒦 : Set (FilteredRingGrading L), CoreArithmeticNs488 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧
      ∀ j, ∀ y ∈ 𝒦, FilteredRingGrading.WittSubspacePointsNs4 (x j) (x' j) y := by
  obtain ⟨𝒦, f, m, p⟩ := CoreArithmeticNs3666.core_arithmetic_mem_lem_1008 h.matrix_linear_eq_lem_3368 fun i j =>
    ⟨(h.matrix_linear_eq_lem_3368 i).convex_measure_iff_lem_44.1 (h.polynomial_rings_prop_lem_2038 i j).1, (h.matrix_linear_eq_lem_3368 i).convex_measure_iff_lem_44.1 (h.polynomial_rings_prop_lem_2038 i j).2⟩
  exact ⟨𝒦, f, m, fun j y hy => (h.matrix_linear_eq_lem_3368 j).convex_measure_iff_lem_44.2 (p j y hy)⟩

end PlacedTensorLiouville
