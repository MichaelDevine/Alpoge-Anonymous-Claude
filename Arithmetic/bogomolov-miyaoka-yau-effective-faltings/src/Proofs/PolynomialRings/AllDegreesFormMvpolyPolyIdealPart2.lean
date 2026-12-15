import Proofs.WittSubspace.AllDegreesFormDefsWittSubspaceExistsPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial

def mvpolyPolyIdealDef_196 (r m : ℕ) : Finset (Fin r →₀ ℕ) := (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X) ^ m
def expSuppCoeffDef {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def IsMvpolyPolyMvpolyEqZeroPred2 {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, MatrixLinearTaylorNs6 m (aeval Φ (aeval G η)) η ∧ MatrixLinearTaylorNs6 m (aeval G (aeval Φ η)) η

def WittSubspaceStruct246 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k : ℕ) (s : Fin r → 𝓞 F) (ℓ H T : ℝ), 0 < m → m ≤ k →
  (∀ x : 𝓞 F, SumStruct134 m x → ∃ P, MatrixLinearTaylorNs6 m (mvpolyPolyMvpolyDef_258 s P) (C x) ∧ MatrixLinearTaylorNs2 ℓ k P (Real.exp T * house (x : F) + Real.exp H)) →
  Nonempty (MatrixDetStruct22 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H T)
def FinrankStruct110 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Δ : 𝓞 F) (G : ℝ), Δ ≠ 0 →
  16 * finrank ℚ F * finrankExpDef_4 F * house (Δ : F) ≤ G → ∃ b, IsFinrankFinrankExistsPred b G ∧ ∀ i, Δ ∣ b i
def LogExpAbsStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logDef_62 F) → ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * zmod_eq_of_measurable_lem F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    IsPresentation s ℓ (2 * 10 ^ 6 * zmod_eq_of_measurable_lem F ^ 2 * (logDef_62 F + Real.log (K + 1)))

def IsWittSubspaceEqPred494 : Prop := MatrixExpStruct → InfPlaceFinrankLogStruct6 → ExpAbsStruct → LogExpAbsStruct
def IsWittSubspaceEqPred908 : Prop := ExpStruct24 → FinrankExpStruct → MvpolyPolyIdealStruct4
def IsWittSubspaceEqPred378 : Prop := ExpStruct24 → FinrankExpStruct → MvpolyPolyIdealStruct62
def IsWittSubspaceEqPred116 : Prop := IsMvpolyPolyIdealExistsPred28 → MvpolyPolyIdealStruct76
def IsWittSubspaceEqPred1040 : Prop := MvpolyPolyIdealStruct76 → MvpolyPolySurjStruct6
def IsWittSubspaceEqPred1416 : Prop := ExpStruct24 → FinrankExpStruct → MvpolyPolyIdealStruct4 → MvpolyPolyIdealStruct62 → MvpolyPolySurjStruct6 → ExpStruct14
def IsWittSubspaceEqPred1346 : Prop := ExpStruct24 → ExpStruct22
def IsWittSubspaceEqPred420 : Prop := ExpStruct24 → ExpStruct14 → ExpStruct22 → ExpStruct6
def IsWittSubspaceEqPred842 : Prop := LogExpAbsStruct → ExpStruct24 → ExpStruct6 → WittSubspaceStruct246 → CoreArithmeticStruct464
def IsPolynomialRingsEqPred1156 : Prop := IdealStruct50 → MvpolyPolySurjStruct2 → IdealStruct28
def IsPolynomialRingsEqPred134 : Prop := IdealStruct50 → AbelianHeightsNs228

end Arithmetic2.AllDegreesForm
