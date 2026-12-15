module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3730Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMvpolyPolyAbsPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSurjIff26Part2
import Proofs.TensorLiouville.MatrixLinearNs938UltraTendsto26Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs3730
variable {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem convex_measure_le_lem_2974 (A B C : M.toCoreArithmeticNs170.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := by
  exact MatrixLinearNs938.convex_measure_le_lem_2974 M A B C
theorem convex_measure_le_lem_3536 (A B C : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := by
  exact MatrixLinearNs938.convex_measure_le_lem_3536 M A B C
theorem convex_measure_le_lem_2880 (A B C : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := by
  exact MatrixLinearNs938.convex_measure_le_lem_2880 M A B C
theorem convex_measure_le_of_mono_lem (t : Matrix κ ι R) (A B : M.toCoreArithmeticNs170.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  exact MatrixLinearNs938.convex_measure_le_of_mono_lem M t A B
theorem matrix_linear_le_of_matrix_lem_42 (t : Matrix κ ι R) (A B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.tensorLiouvilleDef_10 t) (B.tensorLiouvilleDef_10 t) ≤ M.rel A B := by
  exact MatrixLinearNs938.matrix_linear_le_of_matrix_lem_42 M t A B
end CoreArithmeticNs3730
namespace CoreArithmeticNs3730
variable {R : Type} [CommRing R]
theorem tendsto_surj_exists_lem (M : CoreArithmeticNs3730.{u} R) (h : M.CompleteVarieties) : ∃ (N : CoreArithmeticNs3872.{u} R) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toCoreArithmeticNs170.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  exact MatrixLinearNs938.tendsto_surj_exists_lem M h
def _root_.PlacedTensorLiouville.CoreArithmeticNs170.Hom.ConvexMeasureNs58 {M : CoreArithmeticNs170.{u} R} {N : CoreArithmeticNs3730.{u} R} (φ : M.Hom N.toCoreArithmeticNs170) : Prop :=
  ∀ ι [Fintype ι] (B : N.toCoreArithmeticNs170.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B + N.rel B (φ.app ι A) < ε
theorem CompleteVarieties.tendsto_eq_lem_416 {M : CoreArithmeticNs3730.{u} R} (h : M.CompleteVarieties) {ι : Type} [Fintype ι]
    (A : ℕ → M.toCoreArithmeticNs170.Sub ι) (hA : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := MatrixLinearNs938.tendsto_eq_lem_416 h (MatrixLinearNs938.core_arithmetic_iff_lem_8.2 hA)
  exact ⟨B, MatrixLinearNs938.tendsto_iff_lem_6.1 hB⟩
theorem core_arithmetic_prop_of_tendsto_lem_18 {M : CoreArithmeticNs3730.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.toCoreArithmeticNs170.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.CompleteVarieties := by
  refine MatrixLinearNs938.core_arithmetic_prop_of_tendsto_lem_18 fun ι _ A hA => ?_
  obtain ⟨B, hB⟩ := h ι A (MatrixLinearNs938.core_arithmetic_iff_lem_8.1 hA)
  exact ⟨B, MatrixLinearNs938.tendsto_iff_lem_6.2 hB⟩
theorem _root_.PlacedTensorLiouville.CoreArithmeticNs170.Hom.ConvexMeasureNs58.extend_2 {M : CoreArithmeticNs170.{u} R} {N P : CoreArithmeticNs3872.{u} R} {φ : M.Hom N.toCoreArithmeticNs170}
    (hφ : CoreArithmeticNs170.Hom.ConvexMeasureNs58 (N := N.toCoreArithmeticNs3730) φ) (ψ : M.Hom P.toCoreArithmeticNs170) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toCoreArithmeticNs170.Hom P.toCoreArithmeticNs170, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  refine MatrixLinearNs938.convex_measure_nonempty_lem (fun ι _ B ε hε => ?_) h
  obtain ⟨A, hA⟩ := hφ ι B ε hε
  exact ⟨A, by rwa [MatrixLinearNs938.core_arithmetic_le_lem_1270]⟩
theorem convex_measure_eq_of_matrix_lem_96 (M : CoreArithmeticNs3730.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι M.toCoreArithmeticNs170.matrixLinearDef_1282)
    (A : M.toCoreArithmeticNs170.Sub ι) (B : M.toCoreArithmeticNs170.Sub κ) : M.rel (A.matrixMatrixDef_174 t ⊔ B) B = M.rel A (B.matrixDef_742 t) := by
  rw [MatrixLinearNs938.matrix_linear_eq_lem_12718, MatrixLinearNs938.matrix_linear_eq_of_matrix_lem_1278]
theorem convex_measure_eq_lem_7618 (M : CoreArithmeticNs3730.{u} R) {ι : Type} [Fintype ι] (f : M.toCoreArithmeticNs170.matrixLinearDef_1282)
    (A B : M.toCoreArithmeticNs170.Sub ι) :
    M.rel (A.matrixLinearDef_58 f ⊔ B) B = M.rel A (B.IsMatrixLinearIffPred130 f) := by
  rw [MatrixLinearNs938.matrix_linear_eq_lem_12718, MatrixLinearNs938.matrix_linear_eq_lem_8058]
theorem sum_eq_lem_2270 (M : CoreArithmeticNs3730.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.toCoreArithmeticNs170.Sub ι) :
    M.rel (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 B) = ∑ j, M.rel (A j) (B j) := by
  exact MatrixLinearNs938.sum_eq_lem_2270 M A B
theorem card_eq_lem_262 (M : CoreArithmeticNs3730.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (A B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.polynomial_rings_eq_lem_4394 ι) (B.polynomial_rings_eq_lem_4394 ι) = Fintype.card ι * M.rel A B := by
  exact MatrixLinearNs938.card_eq_lem_262 M A B
theorem convex_measure_exists_lem_338 (M : CoreArithmeticNs3730.{u} R) :
    ∃ (N : CoreArithmeticNs3872.{u} R) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170), CoreArithmeticNs170.Hom.ConvexMeasureNs58 (N := N.toCoreArithmeticNs3730) φ ∧
      ∀ ι [Fintype ι] (A B : M.toCoreArithmeticNs170.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hd, hr⟩ := MatrixLinearNs938.MatrixDetLinIndepStruct2 M
  refine ⟨N, φ, fun ι _ B ε hε => ?_, hr⟩
  obtain ⟨A, hA⟩ := hd ι B ε hε
  exact ⟨A, by rwa [MatrixLinearNs938.core_arithmetic_le_lem_1270] at hA⟩
theorem MatrixDetLinIndepStruct2 (M : CoreArithmeticNs3730.{u} R) : ∃ (N : CoreArithmeticNs3872.{u} R) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170),
    ∀ ι [Fintype ι] (A B : M.toCoreArithmeticNs170.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, -, hr⟩ := convex_measure_exists_lem_338 M
  exact ⟨N, φ, hr⟩
end CoreArithmeticNs3730

end PlacedTensorLiouville
