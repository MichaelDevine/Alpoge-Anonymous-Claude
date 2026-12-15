import Proofs.AbelianHeights.HeightTransferConvexMeasureInc
import Proofs.PolynomialRings.ConeCoreArithmeticNs2252
import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

noncomputable section

namespace Arithmetic2.HeightTransfer

open MvPolynomial NumberField Module Height AbcStatement V.SchemeSetting V.EffectiveForm

variable (G G' : ℕ → ℕ)

def IsMvpolyPolyLePred10 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    ((P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, AlgOfSize g (P.x ∘ T) (P.x b)) ∧ ∀ j, Bounded2 g (P.g j)) ∧
      m + k + N ≤ g ∧ ∀ i, QuotOfSize g P.x (f i / P.matrixDetDef_90 (P.x ∘ T) ^ m)) →
    (∀ i (O : ValuationSubring P.K) (b : Fin (P.M + 1)), IsDivisorial ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
      ∃ u : Fin P.n → P.K, P.matrixDetDef_90 u ≠ 0 ∧ f i / (P.x b ^ k * P.matrixDetDef_90 u ^ m) ∈ O ∧
        ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)) →
    (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Exceptional (G (g + finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G (g + finrank ℚ F))

def IsInjExistsPred28 : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (d + 2) → F), d + 2 ≤ g →
  Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ (s : ℕ) (X : MilnorWood.PolynomialRingsNs966.ConvexMeasureNs2086 d), g ≤ s ∧ G^[9] s ≤ G' g ∧
    X.ConvexMeasureNs1988 s X.y ∧ Specialises X.y y ∧ ¬ Exceptional (G^[9] s) (y ∘ X.T)

def PolynomialRingsNs70 : Prop := ∀ (g M : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (M + 1) → F), M + 2 ≤ g → y 0 = 1 →
  ∃ (s : ℕ) (X : ConvexMeasureIncNs M), g ≤ s ∧ G^[9] s ≤ G' g ∧ X.PolynomialRingsNs10 s ∧ Specialises X.x y ∧ ¬ Exceptional (G^[9] s) (y ∘ X.T)

def IsMvpolyPolyLogHeightExistsPred38 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : ConvexMeasureIncNs M) (q : X.K), Data2 g B e p → X.PolynomialRingsNs10 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → AlgOfSize g (X.x ∘ X.T) q → (∀ i, X.AbelianHeightsNs520 B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y →
    Exceptional (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * (count_2 B e y + Real.log |(discr F : ℝ)|) + (k + 1) * logHeight y + G (g + finrank ℚ F)

def IsMvpolyPolyExistsPred58 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : ConvexMeasureIncNs M) (q : X.K), Data2 g B e p → X.PolynomialRingsNs10 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.AbelianHeightsNs520 B m k (aeval X.x (p i) * q)) →
    ∃ (L : ℕ) (q' : X.K), 0 < L ∧ L ≤ G g ∧ q' ≠ 0 ∧ AlgOfSize (G g) (X.x ∘ X.T) q' ∧
      ∀ i, X.AbelianHeightsNs520 B (m * L) ((k + 1) * L) (aeval X.x (p i) ^ L * q')

def AbelianHeightsNs386 : Prop := ∀ G G', IsInjExistsPred28 G G' → PolynomialRingsNs70 G G'
def IsAbelianHeightsLePred44 : Prop := ∀ G₀ G G' : ℕ → ℕ, (∀ b, G₀ b ≤ G b) → Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyLePred10 G₀ → IsMvpolyPolyLogHeightExistsPred38 G'
def ArtinGaloisNs784 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → MilnorWood.Cone.IsPolynomialRingsExistsPred74 G → IsMvpolyPolyExistsPred58 G'
def IsAbelianHeightsEqPred548 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyLogHeightExistsPred38 G → IsMvpolyPolyExistsPred58 G → IsMvpolyPolyLogHeightExistsPred2 G'
def IsCoreArithmeticEqPred906 : Prop := ∀ G G₁ G', CoreArithmeticNs3170 G → Lift G₁ G' → PolynomialRingsNs10.CoreArithmeticNs134 G → PolynomialRingsNs70 G G₁ → IsMvpolyPolyLogHeightExistsPred2 G →
  IsMvpolyPolyExistsPred86 G'

end Arithmetic2.HeightTransfer
