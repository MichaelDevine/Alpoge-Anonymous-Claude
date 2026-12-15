import Proofs.PolynomialRings.BrodyDerivExpLe
import Proofs.PolynomialRings.ConeCoreArithmeticNs2252
import Proofs.AbelianHeights.HeightTransferPolynomialRingsNs966

noncomputable section

namespace Arithmetic2.Brody

open MvPolynomial NumberField Module Height V V.EffectiveForm HeightTransfer Hyperbolic MilnorWood.Cone MilnorWood.PolynomialRingsNs966

variable {M r : ℕ}

def IsClosedSchemeExistsPred (X : ConvexMeasureIncNs M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (v : ℕ) : Prop := ∀ L : ℕ,
  ∃ (m i t : ℕ) (f : Fin t → X.K), L * (i + 1) ≤ m ∧ LinearIndependent ℚ f ∧ (∀ a, X.AbelianHeightsNs520 B m i (f a)) ∧
    m ^ X.n ≤ v * t

def FewOptimal (X : ConvexMeasureIncNs M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (u : ℕ) : Prop := ∃ a : ℕ,
  ∀ (m i t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f → (∀ a, X.AbelianHeightsNs520 B m i (f a)) → t ≤ u * (m + i + a) ^ X.n

def IsMvpolyPolyAbsExistsPred28 (X : ConvexMeasureIncNs M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (c : ℝ) : Prop :=
  ∃ (k : IntermediateField ℚ X.K) (σ : k →+* ℂ), Algebra.IsAlgebraic ℚ k ∧ ArtinGaloisNs60 {y : Space2 (M + 1) | y ≠ 0 ∧
    (∀ (ρ : MvPolynomial (Fin (M + 1)) k) (e : ℕ), ρ.IsHomogeneous e → aeval X.x ρ = 0 → eval₂ σ y ρ = 0) ∧
      ∃ j, aeval y (B j) ≠ 0} c

def IsArtinGaloisMemPred38 {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (e : ℕ) (f : K) : Prop :=
  IsIntegral (ring τ) f ∧ ∀ l O, IsSubmoduleEqPred28 τ l O → f / τ l ^ e ∈ O

def IsPrimeSpectrumPrimeExistsPred : Prop := ∀ (n : ℕ) (X : CoreArithmeticNs2252 n), ∃ a : ℕ, ∀ (e t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f →
  (∀ i, IsArtinGaloisMemPred38 X.τ e (f i)) → t ≤ finrank (IntermediateField.adjoin ℚ (Set.range X.τ)) X.K * (e + a) ^ n

def ConvexMeasureNs62 : Prop := ∀ (g M : ℕ) (X : ConvexMeasureIncNs M), X.PolynomialRingsNs10 g →
  finrank (IntermediateField.adjoin ℚ (Set.range (X.x ∘ X.T))) X.K ≤ g ^ (M + 1)

def IsMvpolyPolyEqPred : Prop := ∀ (M r u v : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : ConvexMeasureIncNs M), IsClosedSchemeExistsPred X B v →
  FewOptimal X B u → X.PolynomialRingsNs966 B (2 * (2 * M + 3) ^ ((M + 1) * u * v * 3 ^ X.n + 1)) 0 X.x

def IsMvpolyPolyLePred2 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : ConvexMeasureIncNs M),
  1 ≤ g * matrixLinearDef_1496 X B → IsClosedSchemeExistsPred X B (2 * g * X.n.factorial)

variable (G : ℕ → ℕ)

def CombinatoricsGraphNs942 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : ConvexMeasureIncNs M),
  Data2 g B e ![] → X.PolynomialRingsNs10 g → (∃ j, aeval X.x (B j) ≠ 0) → ∃ c ≠ (0 : X.K), ∀ m i f, X.AbelianHeightsNs520 B m i f →
    IsArtinGaloisMemPred38 (X.x ∘ X.T) (G g * (m + i)) (c ^ (m + i) * f)

def IsMvpolyPolyExistsPred124 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : ConvexMeasureIncNs M),
  Data2 g B e ![] → X.PolynomialRingsNs10 g → (∃ j, aeval X.x (B j) ≠ 0) → FewOptimal X B (G g)

def IsMvpolyPolyExistsPred270 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : ConvexMeasureIncNs M),
  Data2 g B e ![] → X.PolynomialRingsNs10 g → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → IsMvpolyPolyAbsExistsPred28 X B g → IsClosedSchemeExistsPred X B (G g)

def IsMvpolyPolyLogHeightExistsPred20 (Q : ∀ {M r : ℕ}, ℕ → ConvexMeasureIncNs M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop) : Prop :=
  ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ), Data2 g B e ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : ConvexMeasureIncNs M, 0 < X.n → Specialises X.x y → (∀ ρ, Bounded2 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) → Q g X B) →
    logHeight y ≤ G (g + finrank ℚ F) * (1 + count_2 B e y + Real.log |(discr F : ℝ)|)

def IsAbelianHeightsEqPred638 : Prop := MatrixLinearNs2526.MvpolyPolyPrimeStruct40 → IsPrimeSpectrumPrimeExistsPred
def IsArtinGaloisEqPred2216 : Prop := MatrixLinearNs2526.MvpolyPolyPrimeStruct40 → IsMvpolyPolyPrimeExistsPred56 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyValExistsPred2 G →
  IsMvpolyPolyLogHeightExistsPred G → CombinatoricsGraphNs942 G'
def IsArtinGaloisEqPred332 : Prop := IsPrimeSpectrumPrimeExistsPred → ConvexMeasureNs62 → ∀ G G', Lift G G' → CombinatoricsGraphNs942 G → IsMvpolyPolyExistsPred124 G'
def IsArtinGaloisEqPred1470 : Prop := CoreArithmeticStruct482 → ∀ G G', Lift G G' → (IsMvpolyPolyLogHeightExistsPred20 G fun g X B => IsMvpolyPolyAbsExistsPred28 X B g) → IsMvpolyPolyLogHeightLePred8 G'

end Arithmetic2.Brody
