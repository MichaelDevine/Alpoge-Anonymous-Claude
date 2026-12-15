module
public import Proofs.TensorLiouville.AbelianHeightsNs156MetricCombinatoricsGraphNs176
public import Proofs.AbelianHeights.AbelianHeightsNs156CoeffNatDeg
public import Proofs.AbelianHeights.MatrixLinearNs1572DefsPrimeSpectrumPrime

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField Module AbcStatement Arithmetic2.V.EffectiveForm MatrixLinearNs1572

def PolynomialRingsNs942 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (p q : Finset F), AbelianHeightsFieldNs2 g F →
    p.Nonempty → q.Nonempty → (0 : F) ∉ p → (0 : F) ∉ q → p.card ≤ g → q.card ≤ g →
    (∀ a ∈ p, ht a ≤ g) → (∀ a ∈ q, ht a ≤ g) → ∀ z ∉ p, ∀ w ∉ q, Exceptional (G g) ![z, w] ∨
      ((p.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht z +
        ((q.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht w ≤ IsPrimeSpectrumIdealNormIdealExistsPred40 p q z w + G g

open scoped Classical in
def IsInjSumExistsPred2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F), 1 ≤ M → M ≤ g →
    Function.Injective p → Function.Injective q → (∀ i, ht (p i) ≤ g) → (∀ i, ht (q i) ≤ g) →
      ∀ z w : F, (∀ i, z ≠ p i) → (∀ i, w ≠ q i) → (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
        IsPrimeSpectrumIdealNormIdealExistsPred40 (Finset.univ.image p) (Finset.univ.image q) z w ≤
          ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + G g

def IsCoreArithmeticEqPred1950 : Prop := ∀ G G', Lift G G' → PrimeSpectrumCardValStruct → IsInjSumExistsPred2 G'

def IsInjExistsPred10 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    AbelianHeightsFieldNs2 g F → Function.Injective p → (∀ i, p i ≠ 0) → (∀ i, ht (p i) ≤ g) → ∀ z : F,
      (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) →
        Exceptional (G g) ![z, τ z] ∨ ht z ≤ G g

def IsCoreArithmeticEqPred272 : Prop :=
  ∀ G G', Lift G G' → PolynomialRingsNs942 G → IsInjSumExistsPred2 G → IsInjExistsPred10 G'

def IsFinrankLePred40 (G : ℕ → ℕ) : Prop :=
  ∀ (g c : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (j : F), finrank ℚ F = 2 →
    j ^ 2 = -1 → τ j = -j → c ≤ g → ∀ x y : ℚ,
      Exceptional g ![(x : F) + c + j * y, (x : F) + c - j * y] → Exceptional (G g) ![x, y]

def IsCoreArithmeticEqPred2656 : Prop :=
  ∀ G G', Lift G G' → AbelianHeightsStruct112 → IsMvpolyPolyEqPred24 G → IsMvpolyPolyCoeffNeZeroPred4 G →
    IsFinrankLePred40 G'

def IsCoreArithmeticEqPred1404 : Prop :=
  ∀ G G', Lift G G' → AbelianHeightsStruct112 → IsInjExistsPred10 G → IsFinrankLePred40 G →
    CoreArithmeticFieldNs12 G'

def IsCoreArithmeticEqPred1840 : Prop :=
  ∀ B, CoreArithmeticFieldNs12 B → CoreArithmeticFieldNs30 B ∧ CoreArithmeticFieldNs44 (B 1)

end Corollaries.AbelianHeightsNs156
