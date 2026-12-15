import Proofs.CoreArithmetic.GModWittSubspaceNs122Part2
import Proofs.ConvexMeasure.ConvexMeasureFramesNsFramesAbsLt332

open scoped NNReal
noncomputable section
namespace Arithmetic2.G
open PlacedTensorLiouville PlacedTensorLiouville.Heights

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def coreArithmeticDef_638 {A : Type} [CommRing A] (y : ι → A) : (MatrixLinearNs1586 dep → A) →+ (MatrixLinearNs1586 dep → A) where
  toFun := matrix_linear_exists_lem dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [matrix_linear_exists_lem]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [matrix_linear_exists_lem, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem surj_iff_lem_34 {A : Type} [CommRing A] (y : ι → A) :
    Function.Surjective (coreArithmeticDef_638 (dep := dep) y) := fun v =>
  ⟨matrix_linear_exists_lem dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [coreArithmeticDef_638, matrix_linear_exists_lem]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem abs_lt_lem_466 (hd : ∀ l, dep l ≤ n) (β : WittSubspaceNs122 dep) : WittSubspaceNs122.coreArithmeticDef_96 β < n := lt_of_lt_of_le β.2 (hd _)

end Weights

end Arithmetic2.G
