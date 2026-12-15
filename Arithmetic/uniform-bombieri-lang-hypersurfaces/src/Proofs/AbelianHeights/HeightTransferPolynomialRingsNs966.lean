import Proofs.AbelianHeights.HeightTransferConvexMeasureInc

noncomputable section

namespace Arithmetic2.HeightTransfer

open MvPolynomial NumberField Module Height V.EffectiveForm

variable {M r N : ℕ}

def ConvexMeasureIncNs.PolynomialRingsNs966 (X : ConvexMeasureIncNs M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (v : Fin N → X.K) : Prop :=
  ∃ (s : ℕ) (q : X.K), 0 < s ∧ q ≠ 0 ∧ ∀ i, X.AbelianHeightsNs520 B (m * s) (k * s) (v i ^ s * q)

def ConvexMeasureIncNs.IsMvpolyPolyEqPred128 (X : ConvexMeasureIncNs M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (a b : ℕ) (v : Fin N → X.K) : Prop :=
  ∀ t, X.PolynomialRingsNs966 B (a * t) (b * t + 1) fun i => v i ^ t

def IsContExistsPred2 : Prop := ∀ (M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : ConvexMeasureIncNs M)
  (v : Fin N → X.K), (∀ j, (B j).IsHomogeneous (e j)) → (∃ j, aeval X.x (B j) ≠ 0) → X.PolynomialRingsNs966 B m k v →
    ∃ q ≠ (0 : X.K), ∀ i, X.AbelianHeightsNs520 B (m + 1) (k + (X.n + 1)) (v i * q)

variable (G : ℕ → ℕ)

def IsMvpolyPolyLogHeightExistsPred4 : Prop := ∀ (g M r N a b : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : ConvexMeasureIncNs M), Data2 g B e p → X.PolynomialRingsNs10 g → a + b ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → (X.IsMvpolyPolyEqPred128 B a b fun i => aeval X.x (p i)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y →
    Exceptional (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      (a + 1 / (g + 1) : ℝ) * (count_2 B e y + Real.log |(discr F : ℝ)|) + (b + 1 / (g + 1) : ℝ) * logHeight y +
        G (g + finrank ℚ F)

def IsMvpolyPolyLogHeightExistsPred50 : Prop := ∀ (g M r N a b : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ), Data2 g B e p → a + b ≤ g →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : ConvexMeasureIncNs M, 0 < X.n → Specialises X.x y → (∀ ρ, Bounded2 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      X.IsMvpolyPolyEqPred128 B a b fun i => aeval X.x (p i)) →
    logHeight (fun i => aeval y (p i)) ≤ (a + 1 / (g + 1) : ℝ) * (count_2 B e y + Real.log |(discr F : ℝ)|) +
      (b + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F)

def IsComputableEqPred144 : Prop := Computable (jump const) ∧ IsMvpolyPolyLogHeightExistsPred4 (jump const) ∧ IsMvpolyPolyLogHeightExistsPred50 (jump const)

end Arithmetic2.HeightTransfer
