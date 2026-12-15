import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace WittSubspaceNs246

variable {ι : Type} {dep : ι → ℕ}

def absDef_224 {R : Type} [One R] (u : ι → R) : MatrixLinearNs1586 dep → R
  | (_, false) => 1
  | (β, true) => u (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)

theorem witt_subspace_prop_lem_874 {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : MatrixLinearNs1586 dep) :
    IsUnit (absDef_224 u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem matrix_eq_of_prime_lem_24 {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (WittSubspaceNs46 p))
    (c : σ → WittSubspaceNs46 p) (hc : ∀ α, IsUnit (c α)) (hw : IsFrame w) :
    IsFrame (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold IsFrame
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end WittSubspaceNs246

open WittSubspaceNs246 in
theorem core_arithmetic_eq_lem_20600 : IsCoreArithmeticEqPred2466 := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => absDef_224 u α * P.2 (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep) α l),
    matrix_eq_of_prime_lem_24 _ _ (witt_subspace_prop_lem_874 hu) (((hR K).1 (MatrixLinearNs1586 dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.matrix_linear_exists_lem dep y fun α l => absDef_224 u α * P.2 (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep) α l)) =
      Matrix.of fun α l => absDef_224 u α * P.2 (coreArithmeticDef_1100 K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.matrix_linear_exists_lem, coreArithmeticDef_1100, absDef_224, ← hy]
      ring
    · rfl
  simp only [matrixDef_172, abs_sum_eq_lem_10, CoreArithmeticNs106.IsConvexMeasureExistsPred2, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).IsAbsExistsPred204.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (witt_subspace_prop_lem_874 hu))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
