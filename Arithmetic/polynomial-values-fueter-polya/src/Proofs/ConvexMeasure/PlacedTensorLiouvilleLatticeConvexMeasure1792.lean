module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart36
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23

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
  have h₁ := (hn.polynomial_rings_iff_lem_330 z).1 k
  have h₂ := (hn.polynomial_rings_iff_lem_330 z').1 k'
  have h₃ := hz.convex_measure_iff_lem_230 n
  have h₄ := hz.convex_measure_iff_lem_230 n'
  rw [hz.polynomial_rings_iff_lem_330, hz.polynomial_rings_iff_lem_330]
  rw [convex_measure_eq_lem_500 z n, convex_measure_eq_lem_500 z n'] at h₁
  rw [convex_measure_eq_lem_500 z' n, convex_measure_eq_lem_500 z' n'] at h₂
  constructor <;> linarith

theorem convex_measure_le_lem_2786 {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  rw [h]
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 A B, CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

variable [Infinite K]

theorem convex_measure_le_lem_3304 (x : ConvexMeasureNs1758 Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S) ≤ val (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) + val (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ B) :=
  le_of_tendsto_of_tendsto' (ConvexMeasureNs1758.tendsto_eq_lem_8 x (ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S))
    ((ConvexMeasureNs1758.tendsto_eq_lem_8 x (ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A)).add (ConvexMeasureNs1758.tendsto_eq_lem_8 x (ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ B))) h

namespace ConvexMeasureNs1700
variable {j : ℕ} {s : OnePoint K} {c : ConvexMeasureNs20 M} {F F' : ConvexMeasureNs1758 Λ M →o M.Sub Unit} (hF : ConvexMeasureNs1700 j s c F)
include hF

theorem convex_measure_eq_of_disjoint_lem_74 (x : ConvexMeasureNs1758 Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (polynomial_rings_eq_lem_3802 : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' A) (polynomial_rings_eq_lem_418 : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S) = F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) ⊔ F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ B) :=
  CoreArithmeticExtendNs4.core_arithmetic_eq_of_mono_disjoint_lem F.mono hF.val (inf_le_inf_left x fun _ => hA) (inf_le_inf_left x fun _ => hB)
    (convex_measure_le_lem_3304 x fun t => convex_measure_le_lem_2786 (h t))
    (hAB.mono (hF.convex_measure_le_lem_2848 polynomial_rings_eq_lem_3802 inf_le_right) (hF.convex_measure_le_lem_2848 polynomial_rings_eq_lem_418 inf_le_right))

theorem convex_measure_prop_lem_596 {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hz : FilteredRingGrading.WittSubspacePointsNs4 n n' c.z) (hz' : FilteredRingGrading.WittSubspacePointsNs4 n n' c.z')
    {x : ConvexMeasureNs1758 Λ M} (hx : ∀ t, FilteredRingGrading.ConvexMeasureShiftNs2 n n' (x.1 t)) : FilteredRingGrading.ConvexMeasureShiftNs2 n n' (F x) := by
  obtain ⟨k, k'⟩ := convex_measure_prop_lem_1792 hn c.matrix_linear_eq_lem_3368 hz hz'
  refine (hn.convex_measure_iff_lem_22 _).2 fun a ha => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  have split := hF.convex_measure_eq_of_disjoint_lem_74 x le_top le_top (hn.convex_measure_prop_lem_14 ha).disjoint (k a) (k' (-a)) fun t => by
    rw [inf_top_eq]
    exact (hn.convex_measure_iff_lem_22 _).1 (hx t) a ha
  rw [ConvexMeasureNs1758.convex_measure_eq_lem_700, inf_top_eq] at split
  exact split.trans_le (sup_le_sup (le_inf (F.mono inf_le_left) (hF.convex_measure_le_lem_2848 (k a) inf_le_right))
    (le_inf (F.mono inf_le_left) (hF.convex_measure_le_lem_2848 (k' (-a)) inf_le_right)))

end ConvexMeasureNs1700

end ConvexMeasureNs2026.ConvexMeasureNs2024
end PlacedTensorLiouville
