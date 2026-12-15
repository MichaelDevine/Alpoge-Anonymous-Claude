import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial

def IdealFinrankSumStruct : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)), FinrankExpStruct2 F ω → ∃ ω' : Fin (finrank ℚ F) → F,
    (∀ j k, Algebra.trace ℚ F (ω' k * ((ω j : 𝓞 F) : F)) = if j = k then 1 else 0) ∧
    ∑ j, ((ω j : 𝓞 F) : F) * ω' j = 1 ∧
    (∀ (x : 𝓞 F) k, (x : F) * ω' k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * ω' j) ∧
    (∀ j, house (ω' j) ≤ 2 * finrankLogExpDef F) ∧
    ∀ δ ∈ differentIdeal ℤ (𝓞 F), ∀ j, ∃ z : 𝓞 F, (z : F) = (δ : F) * ω' j

def MvpolyPolySumStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r n : ℕ)
  (s : Fin r → 𝓞 F) (i : Fin r) (t : Fin n → Fin n → ℤ) (ω L : Fin n → MvPolynomial (Fin r) ℤ)
  (δ : 𝓞 F), (∀ j, s i * aeval s (ω j) = ∑ k, (t j k : 𝓞 F) * aeval s (ω k)) →
  (∀ k, s i * aeval s (L k) = ∑ j, (t j k : 𝓞 F) * aeval s (L j)) →
  ∑ j, aeval s (ω j) * aeval s (L j) = δ →
  MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j))
    (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))

def IsMvpolyPolyExpLePred : Prop := ∀ (r k k' : ℕ) (ℓ B B' : ℝ),
  MatrixLinearTaylorNs2 ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 ∧
  (∀ i : Fin r, MatrixLinearTaylorNs2 ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ)) ∧
  (∀ P Q : MvPolynomial (Fin r) ℤ, MatrixLinearTaylorNs2 ℓ k P B → MatrixLinearTaylorNs2 ℓ k Q B' →
    MatrixLinearTaylorNs2 ℓ k (P + Q) (B + B')) ∧
  (∀ (P : MvPolynomial (Fin r) ℤ) (n : ℤ), MatrixLinearTaylorNs2 ℓ k P B →
    MatrixLinearTaylorNs2 ℓ k (C n * P) (|(n : ℝ)| * B)) ∧
  ∀ P : MvPolynomial (Fin r) ℤ, k ≤ k' → B ≤ B' → MatrixLinearTaylorNs2 ℓ k P B → MatrixLinearTaylorNs2 ℓ k' P B'

def IsPolynomialRingsEqPred242 : Prop :=
  IdealFinrankSumStruct → MvpolyPolySumStruct4 → IsMvpolyPolyExpLePred → IsWittSubspaceEqPred378

end Arithmetic2.AllDegreesForm
