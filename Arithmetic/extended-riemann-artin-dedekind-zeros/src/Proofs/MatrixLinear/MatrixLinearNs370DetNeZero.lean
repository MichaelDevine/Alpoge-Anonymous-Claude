module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart33

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι : Type} [Fintype ι]
theorem det_ne_zero_lem_110 (a : K) : ConvexMeasureNs2026.matrixDef_26 (a : OnePoint K) = !![1, -a; 0, 1] := rfl
theorem det_inj_ne_zero_lem_2 (a : K) : (ConvexMeasureNs2026.matrixDef_26 (a : OnePoint K)).det ≠ 0 := by
  simp [det_ne_zero_lem_110, Matrix.det_fin_two_of]
theorem convex_measure_ne_of_inj_lem {k : ℕ} {c : Fin k → K} (h : Function.Injective c) : Pairwise fun v w =>
    ConvexMeasureNs2026.matrixDef_26 (c v : OnePoint K) 0 0 * ConvexMeasureNs2026.matrixDef_26 (c w : OnePoint K) 0 1 ≠
      ConvexMeasureNs2026.matrixDef_26 (c v : OnePoint K) 0 1 * ConvexMeasureNs2026.matrixDef_26 (c w : OnePoint K) 0 0 := fun v w hvw heq =>
  hvw (h (by simpa [det_ne_zero_lem_110] using heq : c w = c v).symm)
theorem convex_measure_iff_lem_88 (U : M.Sub Unit) : ConvexMeasureNs2026.ConvexMeasureNs836 (FilteredRingGrading.propIndicator U : M.F) 1 := by
  refine ⟨fun a => ?_, FilteredRingGrading.convex_measure_le_lem_3596 _ (by norm_num),
    FilteredRingGrading.convex_measure_eq_lem_5914 _ (by norm_num)⟩
  have h0 : a ≤ 0 ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  have h1 : a ≤ 1 ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [FilteredRingGrading.convex_measure_le_lem_1502, h0, h1]
def injDef_84 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ConvexMeasureNs2026.Data2 M k where
  g v := ConvexMeasureNs2026.matrixDef_26 (c v : OnePoint K)
  det v := det_inj_ne_zero_lem_2 (c v)
  IsMatrixLePred24 := convex_measure_ne_of_inj_lem h
  z v := FilteredRingGrading.propIndicator (U v)
  R _ := 1
  int v := convex_measure_iff_lem_88 (U v)
def convexMeasureDef_528 (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit :=
  z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
def injDef_116 (hM : M.mass_2 = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι)
    (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((injDef_84 (ν ∘ σ) h fun v => convexMeasureDef_528 ϑ r (z (σ v)) v).h hM).convex_measure_eq_lem_120 (s, 1)).convex_measure_eq_lem_126 (-(r * ϑ))
  else 0
open Classical in
def injDef_38 (hM : M.mass_2 = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) :
    ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((injDef_84 (ν ∘ σ) h fun v => convexMeasureDef_528 ϑ r (z (σ v)) v).h hM).matrix_linear_le_lem_12
  else 0

end PlacedTensorLiouville.MatrixLinearNs370
