import Proofs.AbelianHeights.MatrixLinearNs320MvpolyPolyStruct152

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open MvPolynomial Module Height AmpleCotangent.MatrixLinearNs326

open Classical in
def CoreArithmeticNs2350 : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (τ : Type) [Fintype τ] (Λ : Set τ) (z : τ → F) (q : ℕ)
    (y : Fin q → τ → F) (b : τ), (∀ l, v (z l) ≤ v (z b)) → (∀ l ∈ Λ, z l ≠ 0) → ∀ I : Fin (q + 1) → τ,
    v (AmpleCotangent.matrixDetDef_16 z y I) / (∏ t, v (if I t ∈ Λ then z (I t) else z b)) * v (z b) ^ (q + 1) ≤
      ⨆ p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ), v (abelianHeightsDef_496 Λ z (Fin.cons z y) p.1 p.2)

def MatrixLinearNs1480 : Prop :=
  AbelianHeightsStruct100 → MatrixLinearNs2472 → IsMvpolyPolyMatrixEqPred12 → PolynomialRingsNs604 → MatrixLinearNs1950 → CoreArithmeticNs2350 →
    MatrixLinearNs2392 → MvpolyPolyFinrankStruct34 → MvpolyPolyDetStruct4 → MvpolyPolyProdStruct → PolynomialRingsNs1162 → PolynomialRingsNs1536 → MvpolyPolyStruct152

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
