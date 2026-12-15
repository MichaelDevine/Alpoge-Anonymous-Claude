import Proofs.PolynomialRings.PolynomialRingsNs232MvpolyPolyStruct156
import Proofs.WittSubspace.CoreArithmeticNs156Matrix690

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

def coreArithmeticDef_558 (B : ℕ → ℕ) : ℕ → ℕ := wittSubspaceDef_166 (E.constantH (E.constantC B))

def coreArithmeticDef_2116 (B : ℕ → ℕ) (q n : ℕ) : ℕ := polynomialRingsDef_354 B (wittSubspaceDef_768 q) (wittSubspaceDef_748 q) (mvpolyPolyDef_960 q) q n

def abelianHeightsDef (B : ℕ → ℕ) (n : ℕ) : ℕ := coreArithmeticDef_2116 (coreArithmeticDef_558 B) 3 (n + 1)

def CoreArithmeticNs2356 : Prop :=
  ∀ B : ℕ → ℕ, Computable B → Computable fun n => 9 * abelianHeightsDef B n * (abelianHeightsDef B n).factorial

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232
