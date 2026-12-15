module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart12
import Proofs.CoreArithmetic.PlacedTensorLiouvilleHomMatrixLinearEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart63
import Proofs.MatrixLinear.PlacedTensorLiouvilleProjectionCombinatoricsGraphNs2Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def CombinatoricsGraphNs2 (A B S : M.Sub Unit) : Prop := S = (S ⊓ A) ⊔ (S ⊓ B)

namespace MatrixLinearNs1896
set_option linter.unusedSectionVars false
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) (c : ConvexMeasureNs20 M)
include hg
theorem matrix_eq_of_det_lem_4 : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.convexMeasureDef_436 g c) = 𝔟.artinGaloisDef_56 := ConvexMeasureNs368.matrix_eq_of_det_lem_4 hg 𝔟 c
omit hg in
theorem matrix_linear_le_of_matrix_lem_82 {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : 𝔟 ≤ h_step_hyp_22880) : 𝔟.convexMeasureDef_436 g c ≤ h_step_hyp_22880.convexMeasureDef_436 g c :=
  ConvexMeasureNs368.matrix_linear_le_of_matrix_lem_82 h g c
theorem matrix_linear_eq_of_det_lem_38 (S : M.Sub Unit) : (const S).convexMeasureDef_436 g c = c.convexMeasureDef_810 Unit S :=
  ConvexMeasureNs368.matrix_linear_eq_of_det_lem_38 hg c S
theorem convex_measure_eq_zero_lem_156 : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' (𝔟.convexMeasureDef_436 g c) := ConvexMeasureNs368.convex_measure_eq_zero_lem_156 𝔟 g c
theorem matrix_linear_eq_of_matrix_lem_578 (j : ℕ) (hj : j ≤ 2 * c.R) :
    (𝔟.convexMeasureDef_436 g c ⊓ c.z.step (c.R - j)) ⊔ c.z.step (c.R - j + 1) = 𝔟.abelianHeightsDef_4 g c.z c.R j := by
  have h := ConvexMeasureNs368.matrix_linear_eq_of_matrix_lem_578 𝔟 g c ⟨j, by omega⟩
  simp only [ConvexMeasureNs368.matrix_linear_le_lem_32, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_one] at h
  exact h
theorem convex_measure_eq_lem_4138 {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (c' : ConvexMeasureNs20 M)
    (m : ℤ) (hz : c'.z = c.z.convex_measure_eq_lem_126 m) (hz' : c'.z' = c.z'.convex_measure_eq_lem_126 (-m)) :
    𝔟.convexMeasureDef_436 g' c' = 𝔟.convexMeasureDef_436 g c :=
  (ConvexMeasureNs368.matrix_linear_eq_of_matrix_det_lem_68 hg hg' h 𝔟 c').trans (ConvexMeasureNs368.det_ne_zero_lem_150 hz hz' hg 𝔟)
theorem convex_measure_eq_lem_6418 (hz : c.z = 0) : 𝔟.convexMeasureDef_436 g c = 𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) :=
  ConvexMeasureNs368.convex_measure_eq_lem_6418 hg 𝔟 hz
theorem convex_measure_eq_lem_4794 (γ : GL (Fin 2) K) : (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).convexMeasureDef_436 (g * γ) c = 𝔟.convexMeasureDef_436 g c := by
  simp only [MatrixLinearNs1896.convexMeasureDef_436, MatrixLinearNs1896.abelianHeightsDef_4, convex_measure_eq_of_matrix_lem_134]
theorem convex_measure_prop_lem_840 {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (c' : ConvexMeasureNs20 N)
    (hz : c'.z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z) (hz' : c'.z' = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z') :
    (𝔟.hom φ).convexMeasureDef_436 g c' = φ.app Unit (𝔟.convexMeasureDef_436 g c) :=
  ConvexMeasureNs368.convex_measure_prop_lem_840 φ hg 𝔟 c hφ c' hz hz'
omit hg in
theorem matrix_linear_eq_lem_8500 (Λ : ConvexMeasureNs412 K) (s : OnePoint K) :
    (𝔟.pull Λ).convexMeasureDef_436 (matrixDef_26 s) (c.smul Λ.q) = 𝔟.convexMeasureDef_436 (matrixDef_26 (Λ.up 1 s)) c :=
  ConvexMeasureNs368.matrix_linear_eq_lem_8500 𝔟 c Λ s
theorem convex_measure_le_lem_3764 (y : M.F) :
    𝔟.convex_measure_le_lem_46 g y - 𝔟.convex_measure_le_lem_46 g c.z ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convexMeasureDef_436 g c)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z') :=
  ConvexMeasureNs368.convex_measure_le_lem_3764 hg 𝔟 c y
theorem convex_measure_le_lem_3666 (c' : ConvexMeasureNs20 M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, CombinatoricsGraphNs2 A B (c.z.step a) ∧ CombinatoricsGraphNs2 A B (c.z'.step a) ∧ CombinatoricsGraphNs2 A B (c'.z.step a) ∧
      CombinatoricsGraphNs2 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    ConvexMeasureNs2062.convexMeasureDef_34 (𝔟.convexMeasureDef_436 g c) (𝔟.convexMeasureDef_436 g c') ≤ 4 * ConvexMeasureNs826.matrixLinearDef_900 B := by
  refine ConvexMeasureNs368.convex_measure_le_lem_3666 hg 𝔟 c c' hAB (fun a S hS => ?_) he
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl
  exacts [h₁, h₂, h₃, h₄]
end MatrixLinearNs1896

theorem CoreArithmeticNs2430.convex_measure_eq_of_matrix_det_lem_20 (b : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : ConvexMeasureNs20 M) :
    ConvexMeasureRingNs fun a => (b.step a).convexMeasureDef_436 g c :=
  b.convex_measure_eq_of_mono_lem_18 (fun 𝔟 => 𝔟.convexMeasureDef_436 g c) (fun _ _ h => ConvexMeasureNs368.matrix_linear_le_of_matrix_lem_82 h g c)
    ((ConvexMeasureNs368.matrix_linear_eq_of_det_lem_38 hg c ⊤).trans (c.convex_measure_eq_lem_4608 Unit))
    ((ConvexMeasureNs368.matrix_linear_eq_of_det_lem_38 hg c ⊥).trans (c.matrix_le_lem_14 Unit))
def CoreArithmeticNs2430.convexMeasureDef_436 (b : CoreArithmeticNs2430 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (c : ConvexMeasureNs20 M) : M.F :=
  (b.convex_measure_eq_of_matrix_det_lem_20 hg c).convexMeasureDef_370
end ConvexMeasureNs2026
end PlacedTensorLiouville
