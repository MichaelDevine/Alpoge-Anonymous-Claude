module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart81
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs2024

section Lattice
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_prop_lem_1792 {n n' z z' : FilteredRingGrading L} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hz : FilteredRingGrading.ConvexMeasureShiftNs z z') (k : FilteredRingGrading.WittSubspacePointsNs4 n n' z)
    (k' : FilteredRingGrading.WittSubspacePointsNs4 n n' z') : FilteredRingGrading.WittSubspacePointsNs4 z z' n ∧ FilteredRingGrading.WittSubspacePointsNs4 z z' n' := by
  rw [FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 hn] at k k'
  rw [FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 hz, FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 hz]
  constructor <;> linarith [FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_230 hz n, FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_230 hz n', convex_measure_eq_lem_500 n z, convex_measure_eq_lem_500 n z', convex_measure_eq_lem_500 n' z, convex_measure_eq_lem_500 n' z']

theorem convex_measure_le_lem_2786 {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  subst h
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 A B, CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

variable [Infinite K]

theorem convex_measure_le_lem_3304 (x : ConvexMeasureNs1758 Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S) ≤ val (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) + val (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ B) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  exact le_of_tendsto_of_tendsto' (ConvexMeasureNs1758.tendsto_eq_lem_8 x _) ((ConvexMeasureNs1758.tendsto_eq_lem_8 x _).add (ConvexMeasureNs1758.tendsto_eq_lem_8 x _)) h

namespace ConvexMeasureNs1700
variable {j : ℕ} {s : OnePoint K} {c : ConvexMeasureNs20 M} {F F' : ConvexMeasureNs1758 Λ M →o M.Sub Unit} (hF : ConvexMeasureNs1700 j s c F)
include hF

theorem convex_measure_eq_of_disjoint_lem_74 (x : ConvexMeasureNs1758 Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (polynomial_rings_eq_lem_3802 : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' A) (polynomial_rings_eq_lem_418 : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S) = F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) ⊔ F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ B) := by
  have up : ∀ {T : M.Sub Unit}, T ≤ S → F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ T) ≤ F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S) := fun {T} hT => by
    have hc : ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ T ≤ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S := by rw [← inf_eq_left.2 hT, ConvexMeasureNs1758.convex_measure_eq_lem_7218]; exact inf_le_right
    exact F.monotone (inf_le_inf_left _ hc)
  have hP := hF.convex_measure_le_lem_2848 polynomial_rings_eq_lem_3802 (x := x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) inf_le_right
  have hQ := hF.convex_measure_le_lem_2848 polynomial_rings_eq_lem_418 (x := x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ B) inf_le_right
  have bot := (hAB.mono hP hQ).eq_bot
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 (sup_le (up hA) (up hB)) ?_).symm
  have mod := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A)) (F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ B))
  rw [bot, CoreArithmeticExtendNs4.val_bot, hF.val, hF.val] at mod
  linarith [hF.val (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S), convex_measure_le_lem_3304 x fun t => convex_measure_le_lem_2786 (h t)]

theorem convex_measure_prop_lem_596 {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hz : FilteredRingGrading.WittSubspacePointsNs4 n n' c.z) (hz' : FilteredRingGrading.WittSubspacePointsNs4 n n' c.z')
    {x : ConvexMeasureNs1758 Λ M} (hx : ∀ t, FilteredRingGrading.ConvexMeasureShiftNs2 n n' (x.1 t)) : FilteredRingGrading.ConvexMeasureShiftNs2 n n' (F x) := by
  have hk := convex_measure_prop_lem_1792 hn c.matrix_linear_eq_lem_3368 hz hz'
  refine (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_22 hn (F x)).2 fun a ha => ?_
  have e := hF.convex_measure_eq_of_disjoint_lem_74 x le_top le_top (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_prop_lem_14 hn ha).disjoint (hk.1 a) (hk.2 (-a)) fun t => by
    rw [inf_top_eq]; exact (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_22 hn _).1 (hx t) a ha
  rw [ConvexMeasureNs1758.convex_measure_eq_lem_700, inf_top_eq] at e
  have part : ∀ {T : M.Sub Unit}, FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' T → F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ T) ≤ F x ⊓ T := fun hT =>
    le_inf (F.monotone inf_le_left) (hF.convex_measure_le_lem_2848 hT inf_le_right)
  exact le_antisymm (e.le.trans (sup_le_sup (part (hk.1 a)) (part (hk.2 (-a))))) (sup_le inf_le_left inf_le_left)

end ConvexMeasureNs1700

end ConvexMeasureNs2026.ConvexMeasureNs2024
end PlacedTensorLiouville
