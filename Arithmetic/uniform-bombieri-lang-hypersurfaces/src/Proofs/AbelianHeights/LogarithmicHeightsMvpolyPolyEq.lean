import Proofs.AbelianHeights.BrodyMatrixLinear1496
import Proofs.SchemesCurves.Log2OffBoundary

noncomputable section

namespace Arithmetic2.LogarithmicHeights

open MvPolynomial NumberField Module Height V.SchemeSetting V.EffectiveForm HeightTransfer Hyperbolic Brody

def IsMvpolyPolyEqPred118 {M r : ℕ} (X : ConvexMeasureIncNs M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : ℕ) : Prop :=
  Log2.IsLogGeneralType (fun j => map (algebraMap ℤ ℚ) (B j)) e X.x X.n

variable (G : ℕ → ℕ)

def GeneralWith : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : ConvexMeasureIncNs M),
  Data2 g B (fun _ => e) ![] → X.PolynomialRingsNs10 g → (∃ j, aeval X.x (B j) ≠ 0) → IsMvpolyPolyEqPred118 X B e →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y → Exceptional (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count_2 B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def SpecialWith : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), Data2 g B (fun _ => e) ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * count_2 B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : ConvexMeasureIncNs M, 0 < X.n ∧ X.PolynomialRingsNs10 (G g) ∧ Specialises X.x y ∧
        (∀ ρ, Bounded2 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ IsMvpolyPolyEqPred118 X B e

def HyperbolicWith : Prop := ∀ (g M r s e a' t : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ), M + r ≤ g →
  (∀ i, IsForm g (a i) (E i)) → (∀ j, IsForm g e (B j)) → IsForm t a' h →
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F), Exceptional g ![(θ : F)] →
    IsPolynomialRingsExistsPred476 (cone_2 (σ θ) E B) {x | value_2 (σ θ) x h = 0} → ∀ y ∈ cone_2 (θ : F) E B, value_2 (θ : F) y h ≠ 0 →
      logHeight y ≤ G g * boundary_2 (θ : F) B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def General : Prop := GeneralWith fun g => ack 19 (g + 5)

def WittSubspaceNs904 : Prop := SpecialWith fun g => ack 21 (g + 5)

def Hyperbolic : Prop := HyperbolicWith fun g => ack 21 (g + 5)

end Arithmetic2.LogarithmicHeights
