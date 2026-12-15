import Proofs.AbelianHeights.LogarithmicHeightsMvpolyPolyEq
import Proofs.SchemesCurves.SchemeSettingBombieriLang

noncomputable section

namespace Arithmetic2.LogarithmicHeights

open MvPolynomial NumberField Module Height V.SchemeSetting V.EffectiveForm HeightTransfer Hyperbolic Brody

variable {M r : ℕ}

def IsAbelianHeightsEqZeroPred8 (X : ConvexMeasureIncNs M) (O : ValuationSubring X.K) (b : Fin (M + 1)) : Prop :=
  (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) ∧ X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O

def MatrixLinearNs2764 (X : ConvexMeasureIncNs M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (O : ValuationSubring X.K) (b : Fin (M + 1)) : Prop :=
  ∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1

def IsValMvpolyPolyExistsPred (X : ConvexMeasureIncNs M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) : Prop := ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K),
  (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) ∧ ∀ i O b, IsAbelianHeightsEqZeroPred8 X O b → ∃ u : Fin X.n → X.K,
    (∀ l, u l ≠ 0) ∧ O.valuation (f i) ≤ O.valuation (X.combinatorics_graph_le_lem_16 u) ^ m ∧ (MatrixLinearNs2764 X B O b → ∀ l, O.valuation (u l) = 1)

def IsMvpolyPolyLtPred8 : Prop := ∀ (M r N s d : ℕ) (X : ConvexMeasureIncNs M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (k : Type) [Field k]
  [NumberField k] [Algebra k X.K] (g : Fin s → MvPolynomial (Fin N) k) (x : Fin N → X.K), 0 < X.n →
  Log2.IsLogGeneralType g d x X.n → (∀ O b, IsAbelianHeightsEqZeroPred8 X O b → MatrixLinearNs2764 X B O b → Log2.OffBoundary g d x O) → IsValMvpolyPolyExistsPred X B

def IsAbelianHeightsEqPred214 : Prop := MatrixDetInjStruct2 → IsMvpolyPolyLtPred8

def IsMvpolyPolyLtPred20 : Prop := IsMvpolyPolyLtPred8 → ∀ (M r e : ℕ) (X : ConvexMeasureIncNs M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), 0 < X.n →
  (∀ j, (B j).IsHomogeneous e) → IsMvpolyPolyEqPred118 X B e → IsValMvpolyPolyExistsPred X B

def WittSubspaceNs138 (m₀ : ℕ → ℕ) : Prop := ∀ (M r : ℕ) (X : ConvexMeasureIncNs M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ),
  0 < X.n → (∀ j, (B j).IsHomogeneous (e j)) → (∃ j, aeval X.x (B j) ≠ 0) → IsValMvpolyPolyExistsPred X B →
    ∃ f : Fin (X.n + 1) → X.K, (∀ i, X.AbelianHeightsNs520 B (m₀ X.n) 0 (f i)) ∧
      AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0

def IsMvpolyPolyExistsPred206 (G : ℕ → ℕ) : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ),
  Data2 g B e ![] → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * count_2 B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : ConvexMeasureIncNs M, 0 < X.n ∧ X.PolynomialRingsNs10 (G g) ∧ Specialises X.x y ∧
        (∀ ρ, Bounded2 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ IsValMvpolyPolyExistsPred X B

def ArtinGaloisNs2346 : Prop := SchemesCurvesStruct278 → Log2.MvpolyPolyAbsStruct4 → IsMvpolyPolyLtPred8 →
  ∀ G G', Lift G G' → IsMvpolyPolyExistsPred206 G → HyperbolicWith G'

end Arithmetic2.LogarithmicHeights
