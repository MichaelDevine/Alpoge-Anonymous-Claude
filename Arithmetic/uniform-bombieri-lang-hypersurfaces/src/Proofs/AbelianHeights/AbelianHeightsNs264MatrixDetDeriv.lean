import Proofs.AbelianHeights.HeightTransferConvexMeasureInc

noncomputable section

namespace Arithmetic2.AbelianHeightsNs264

open MvPolynomial NumberField Module Height V.SchemeSetting V.EffectiveForm HeightTransfer

variable {M : ℕ}

def matrixDetDerivDef (X : ConvexMeasureIncNs M) (u : Fin X.n → X.K) : X.K := (Matrix.of fun i j => X.D j (u i)).det

def Regular2 (X : ConvexMeasureIncNs M) (m : ℕ) (f : X.K) : Prop := ∀ O : ValuationSubring X.K, IsDivisorial ℚ X.n O →
  ∃ u : Fin X.n → X.K, (∀ l, u l ∈ O) ∧ matrixDetDerivDef X u ≠ 0 ∧ f / matrixDetDerivDef X u ^ m ∈ O

def ContainsSpecialLinear (X : ConvexMeasureIncNs M) (m : ℕ) : Prop := ∃ q : X.K, q ≠ 0 ∧ ∀ i, Regular2 X m (X.x i * q)

def witt_subspace_eq_zero_lem (E : Set (MvPolynomial (Fin (M + 1)) ℤ)) (ρ : MvPolynomial (Fin (M + 1)) ℤ) (F : Type) [Field F] :
    Set (Fin (M + 1) → F) := {z | z 0 = 1 ∧ (∀ P ∈ E, aeval z P = 0) ∧ aeval z ρ ≠ 0}

variable (G : ℕ → ℕ)

def IsMvpolyPolyLogHeightExistsPred10 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : ConvexMeasureIncNs M) (q : X.K), Data2 g B e p → X.PolynomialRingsNs10 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.AbelianHeightsNs520 B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y →
    Exceptional (G g) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤ m * count_2 B e y +
      (k + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsMvpolyPolyLogHeightExistsPred54 : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Fin (M + 1)) ℤ)) (ρ : MvPolynomial (Fin (M + 1)) ℤ),
  M ≤ g → (∀ P ∈ E, Bounded2 g P) → (∀ (F : Type) [Field F] [NumberField F], (witt_subspace_eq_zero_lem E ρ F).Finite) →
  (∀ X : ConvexMeasureIncNs M, 2 ≤ X.n → X.x ∈ witt_subspace_eq_zero_lem E ρ X.K → ∃ m ≤ g, ContainsSpecialLinear X m) →
  ∀ (F : Type) [Field F] [NumberField F], ∀ y ∈ witt_subspace_eq_zero_lem E ρ F,
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def ExplicitInequalities : Prop := (IsMvpolyPolyLogHeightExistsPred10 fun g => ack 18 (g + 5)) ∧ IsMvpolyPolyLogHeightExistsPred54 fun g => ack 20 (g + 5)

end Arithmetic2.AbelianHeightsNs264
