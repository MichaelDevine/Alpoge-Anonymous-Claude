import Proofs.CoreArithmetic.EConvexMeasureNs412Part2
import Proofs.CoreArithmetic.CoreArithmeticNs48DisjointExistsPred12Part2
import Proofs.CoreArithmetic.PolynomialRingsNs34MatrixLinearNs1182Part2
import Proofs.CoreArithmetic.GModWittSubspaceNs122Part3

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34

def matrix_linear_exists_lem_20 {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → convexMeasureDef_52) : τ → convexMeasureDef_52 :=
  fun β ω => φ (fun α => Z α ω) β
def sumDef_428 {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) :
    σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def CoreArithmeticNs82 {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'

end Arithmetic2.E.CoreArithmeticNs3364
