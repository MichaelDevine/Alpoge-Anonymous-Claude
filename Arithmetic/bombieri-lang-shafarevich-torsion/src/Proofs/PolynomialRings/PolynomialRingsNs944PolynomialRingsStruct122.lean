module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.PolynomialRingsNs944
open MvPolynomial
open scoped NNReal

def PolynomialRingsStruct122 : Prop := ∀ (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F] (s : ArtinGaloisDefsNs6) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F), MatrixLinearRelationsNs → CoreArithmeticNs1794 s v → IsFrame v T → ∃ D : Fin g → Derivation ArtinGaloisStruct462 F F,
    (∀ i j, D j (T i) = if i = j then 1 else 0) ∧ (∀ j f, v f ≤ 1 → v (D j f) ≤ 1) ∧
      ∀ j f, v f < 1 → v (D j f) < 1

def MvpolyPolyCoeffStruct8 : Prop := ∀ (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F] (s : ArtinGaloisDefsNs6) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F) (P : MvPolynomial (Fin g) ArtinGaloisStruct462), (∀ c, v (algebraMap ArtinGaloisStruct462 F c) = s.v c) → (∀ i, v (T i) ≤ 1) →
  (∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) →
  (∀ m, s.v (P.coeff m) ≤ 1) → (∃ m, s.v (P.coeff m) = 1) → (∀ m, s.v (P.coeff m) = 1 → ∀ j, s.p ∣ m j) →
  0 < P.totalDegree → v (aeval T P) < 1 →
    ∃ Q : MvPolynomial (Fin g) ArtinGaloisStruct462, (∀ m, s.v (Q.coeff m) ≤ 1) ∧ (∃ m, s.v (Q.coeff m) = 1) ∧
      Q.totalDegree < P.totalDegree ∧ v (aeval T Q) < 1

end Arithmetic2.AbelianHeights.Dual.PolynomialRingsNs944
