module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphNs2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart41
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart32
import Proofs.ConvexMeasure.PlacedTensorLiouvilleLatticeConvexMeasure1792

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs1758
theorem convex_measure_eq_lem_3696 (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) : ∃ F : ConvexMeasureNs1758 Λ M →o M.Sub Unit, (∀ x, val (F x) = val x) ∧
    F ⊤ = ⊤ ∧ ∀ i 𝔟 h, F (gen Λ (j + i) 𝔟 h) = 𝔟.convexMeasureDef_436 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (ConvexMeasureNs2024.convex_measure_eq_lem_7318 j s c).imp fun _ h => ⟨h.val, h.top, h.gen⟩
def convexMeasureDef_596 (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) : ConvexMeasureNs1758 Λ M →o M.Sub Unit := (convex_measure_eq_lem_3696 j s c).choose
theorem convex_measure_eq_lem_7026 (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) (x : ConvexMeasureNs1758 Λ M) : val (convexMeasureDef_596 j s c x) = val x :=
  (convex_measure_eq_lem_3696 j s c).choose_spec.1 x
theorem convex_measure_eq_lem_2028 (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) : convexMeasureDef_596 j s c (⊤ : ConvexMeasureNs1758 Λ M) = ⊤ :=
  (convex_measure_eq_lem_3696 j s c).choose_spec.2.1
theorem convex_measure_eq_lem_2278 (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) (i : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) :
    convexMeasureDef_596 j s c (gen Λ (j + i) 𝔟 h) = 𝔟.convexMeasureDef_436 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (convex_measure_eq_lem_3696 j s c).choose_spec.2.2 i 𝔟 h
private theorem convex_measure_eq_lem_1220 (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) : ConvexMeasureNs2024.ConvexMeasureNs1700 j s c (convexMeasureDef_596 (Λ := Λ) j s c) :=
  ⟨convex_measure_eq_lem_7026 j s c, convex_measure_eq_lem_2278 j s c⟩
end ConvexMeasureNs1758

namespace ConvexMeasureNs1422
def convexMeasureDef_436 (ξ : ConvexMeasureNs1422 Λ M) (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) : M.F :=
  FilteredRingGrading.convex_measure_prop_lem_10 (ConvexMeasureNs1758.convexMeasureDef_596 j s c) (ConvexMeasureNs1758.convex_measure_eq_lem_7026 j s c) (ConvexMeasureNs1758.convex_measure_eq_lem_2028 j s c) ξ
variable (ξ η : ConvexMeasureNs1422 Λ M) (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M)
theorem convex_measure_eq_lem_3086 : (ξ.convexMeasureDef_436 j s c).schemes_curves_eq_lem_2 = ξ.schemes_curves_eq_lem_2 := FilteredRingGrading.convex_measure_eq_lem_2496 _ _ _ ξ
theorem convex_measure_le_lem_2768 : norm_integral_eq_of_measurable_lem (ξ.convexMeasureDef_436 j s c) = norm_integral_eq_of_measurable_lem ξ := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ ξ ξ).2
theorem convex_measure_le_lem_284 : tensorLiouvilleDef_126 ξ η ≤ tensorLiouvilleDef_126 (ξ.convexMeasureDef_436 j s c) (η.convexMeasureDef_436 j s c) := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ ξ η).1
theorem convex_measure_le_lem_1392 : dist (ξ.convexMeasureDef_436 j s c) (η.convexMeasureDef_436 j s c) ≤ dist ξ η := by
  simpa [convexMeasureDef_436] using (FilteredRingGrading.convex_measure_eq_lem_5148 _ (ConvexMeasureNs1758.convex_measure_eq_lem_7026 j s c) (ConvexMeasureNs1758.convex_measure_eq_lem_2028 j s c)).dist_le_mul ξ η
theorem convex_measure_eq_lem_6036 (a : ℝ≥0) : convexMeasureDef_436 (a • ξ) j s c = a • ξ.convexMeasureDef_436 j s c := FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _ a ξ
theorem convex_measure_eq_lem_7330 (y : M.F) : (IsAbelianHeightsLePred24 Λ y).convexMeasureDef_436 j s c = c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y :=
  FilteredRingGrading.ext (funext fun _ => (ConvexMeasureNs1758.convex_measure_eq_lem_1220 j s c).IsAbelianHeightsLePred24 _)
theorem convex_measure_eq_zero_lem_156 : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (ξ.convexMeasureDef_436 j s c) := fun _ => (ConvexMeasureNs1758.convex_measure_eq_lem_1220 j s c).polynomial_rings_prop_lem_2038 _
theorem convex_measure_eq_lem_6418 (hz : c.z = 0) : ξ.convexMeasureDef_436 j s c = ξ.convex_measure_eq_lem_120 s := FilteredRingGrading.ext (funext fun _ => (ConvexMeasureNs1758.convex_measure_eq_lem_1220 j s c).mvpoly_poly_eq_lem_20 hz _)
theorem convex_measure_eq_lem_7470 : ξ.convexMeasureDef_436 (j + 1) s (c.smul Λ.q) = ξ.convexMeasureDef_436 j s c :=
  FilteredRingGrading.ext (funext fun _ => (ConvexMeasureNs1758.convex_measure_eq_lem_1220 _ s _).convex_measure_mem_lem_14 (ConvexMeasureNs1758.convex_measure_eq_lem_1220 j s c).computable_eq_lem_30 _)
theorem convex_measure_eq_lem_4138 (c' : ConvexMeasureNs20 M) (m : ℤ) (hz : c'.z = c.z.convex_measure_eq_lem_126 m) (hz' : c'.z' = c.z'.convex_measure_eq_lem_126 (-m)) :
    ξ.convexMeasureDef_436 j s c' = ξ.convexMeasureDef_436 j s c :=
  FilteredRingGrading.ext (funext fun _ => (ConvexMeasureNs1758.convex_measure_eq_lem_1220 j s c').convex_measure_mem_lem_14 ((ConvexMeasureNs1758.convex_measure_eq_lem_1220 j s c).congr m hz hz') _)
theorem _root_.PlacedTensorLiouville.ConvexMeasureNs2026.CoreArithmeticNs2430.convex_measure_eq_lem_6366 (b : CoreArithmeticNs2430 M) :
    (b.convexMeasureDef_74 Λ j).convexMeasureDef_436 j s c = b.convexMeasureDef_436 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem j s)) (by rw [det_ne_zero_lem_108]; exact one_ne_zero) c :=
  FilteredRingGrading.ext (funext fun a => (ConvexMeasureNs1758.convex_measure_eq_lem_1220 j s c).convex_measure_eq_lem_7670 (b.step a) (b.deg a))
theorem convex_measure_eq_lem_4794 [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).convexMeasureDef_436 j s c = ξ.convexMeasureDef_436 j (γ • s) c :=
  FilteredRingGrading.ext (funext fun _ => (ConvexMeasureNs1758.convex_measure_eq_lem_1220 j _ c).artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ (ConvexMeasureNs1758.convex_measure_eq_lem_1220 j s c) rfl _)
theorem convex_measure_prop_lem_840 {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (c' : ConvexMeasureNs20 N)
    (hz : c'.z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z) (hz' : c'.z' = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z') :
    (ξ.hom φ hφ).convexMeasureDef_436 j s c' = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (ξ.convexMeasureDef_436 j s c) :=
  FilteredRingGrading.ext (funext fun _ => (ConvexMeasureNs1758.convex_measure_eq_lem_1220 j s c).hom φ hφ (ConvexMeasureNs1758.convex_measure_eq_lem_1220 j s c') hz hz' _)
theorem convex_measure_le_lem_3764 (y : M.F) : convex_measure_le_lem_46 s y ξ - convex_measure_le_lem_46 s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    tensorLiouvilleDef_126 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (ξ.convexMeasureDef_436 j s c) := (ConvexMeasureNs1758.convex_measure_eq_lem_1220 j s c).matrix_linear_le_lem_660 y ξ
theorem convex_measure_le_lem_3666 (c' : ConvexMeasureNs20 M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, CombinatoricsGraphNs2 A B (c.z.step a) ∧ CombinatoricsGraphNs2 A B (c.z'.step a) ∧ CombinatoricsGraphNs2 A B (c'.z.step a) ∧
      CombinatoricsGraphNs2 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (a : ℝ) :
    ConvexMeasureNs2062.convexMeasureDef_34 ((ξ.convexMeasureDef_436 j s c).step a) ((ξ.convexMeasureDef_436 j s c').step a) ≤ 4 * ConvexMeasureNs826.matrixLinearDef_900 B :=
  (ConvexMeasureNs1758.convex_measure_eq_lem_1220 j s c).convex_measure_le_lem_2732 (ConvexMeasureNs1758.convex_measure_eq_lem_1220 j s c') hAB hs he _
theorem convex_measure_prop_lem_1604 {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hξ : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 n n' (ξ.convex_measure_eq_lem_120 t))
    (hz : FilteredRingGrading.WittSubspacePointsNs4 n n' c.z) (hz' : FilteredRingGrading.WittSubspacePointsNs4 n n' c.z') : FilteredRingGrading.WittSubspacePointsNs4 n n' (ξ.convexMeasureDef_436 j s c) :=
  fun a => (ConvexMeasureNs1758.convex_measure_eq_lem_1220 j s c).convex_measure_prop_lem_596 hn hz hz' fun t => hξ t a
end ConvexMeasureNs1422
end ConvexMeasureNs2026
end PlacedTensorLiouville
