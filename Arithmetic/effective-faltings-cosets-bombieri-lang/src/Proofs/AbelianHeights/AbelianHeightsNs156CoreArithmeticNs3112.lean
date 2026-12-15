module
public import Proofs.TensorLiouville.AbelianHeightsNs156MetricCombinatoricsGraphNs176
public import Proofs.AbelianHeights.AbelianHeightsNs156CoeffNatDeg
public import Proofs.AbelianHeights.MatrixLinearNs1572AbelianHeights716

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm MatrixLinearNs1572

def CoreArithmeticNs3112 (Γ : Set ℂ) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = absDef_524 a b c) ∨
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def IsAbelianHeightsExistsPred292 (b : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ) : Prop :=
  TensorLiouvilleNs52 b S p ∨ ∃ Γ, CoreArithmeticNs3112 Γ ∧ (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧
    TensorLiouvilleNs52 b (S \ Γ) p

def abelianHeightsDef_602 {K : Type} [Field K] (α β γ δ z w : K) : K := α * (z * w) + β * z + γ * w + δ

def IsSeparableCoeffNatDegEqPred (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℚ[X]), f.Separable → f.natDegree = 6 → (∀ k, AbelianHeightsFieldNs6 g (f.coeff k)) →
    ∀ x y : ℚ, f.eval x = y ^ 2 → AbelianHeightsFieldNs6 (G g) x

def IsCoreArithmeticEqPred2276 : Prop :=
  ∀ G G', Lift G G' → CoeffNatDegAbsStruct → AbelianHeightsStruct112 → IsCoprimeSeparableNatDegNeZeroPred2 G → IsSeparableCoeffNatDegEqPred G'

def IsInjNeZeroPred6 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), IsNormExistsPred32 S → 0 ∈ S → 1 ∈ S → ∀ w : Fin 5 → ℂ,
    Function.Injective w → (∀ j, w j ∈ S ∧ (w j).im ≠ 0 ∧ AbelianHeightsFieldNs g (w j) 0 ∧
      AbelianHeightsFieldNs g (w j) 1) → ∀ z ∈ S, z.im = 0 → AbelianHeightsFieldNs (G g) z 0 ∧ AbelianHeightsFieldNs (G g) z 1

def IsAbelianHeightsEqPred650 : Prop := ∀ G G', Lift G G' → IsSeparableCoeffNatDegEqPred G → IsInjNeZeroPred6 G'

def IsAbelianHeightsExistsPred44 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (u₀ u₁ z o : ℂ), u₀ ≠ u₁ → AbelianHeightsFieldNs g u₀ u₁ → AbelianHeightsFieldNs g z u₀ →
    AbelianHeightsFieldNs g z u₁ → AbelianHeightsFieldNs g o u₀ → AbelianHeightsFieldNs g o u₁ → (∃ t : ℚ, dist z o = t) →
      AbelianHeightsFieldNs (G g) z o

def IsAbelianHeightsEqPred226 : Prop := ∀ G G', Lift G G' → IsAbelianHeightsExistsPred44 G'

def IsAbelianHeightsNeZeroPred6 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), IsNormExistsPred32 S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    IsEuclidInjMemPred 2 g (G g) S (absDef_524 a b c)

def IsAbelianHeightsEqPred184 : Prop := ∀ G G', Lift G G' → IsInjNeZeroPred6 G → IsAbelianHeightsNeZeroPred6 G'

def IsAbelianHeightsLtPred2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), IsNormExistsPred32 S → ∀ (c : ℂ) (r : ℝ), 0 < r →
    IsEuclidInjMemPred 3 g (G g) S (Metric.sphere c r)

def IsAbelianHeightsEqPred242 : Prop :=
  ∀ G G', Lift G G' → IsAbelianHeightsExistsPred44 G → IsAbelianHeightsNeZeroPred6 G → IsAbelianHeightsLtPred2 G'

def IsLogHeightLogAbsNeZeroPred : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (x : ι → F),
    Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i)

open scoped Classical in
def IsSumExistsPred96 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (M : ℕ) (p : Fin M → F)
    (A B : F[X]), M ≤ g → (∀ i, ht (p i) ≤ g) → MatrixLinearNs1500 g A → MatrixLinearNs1500 g B →
      (∀ i, abelianHeightsDef_716 A B (p i) (τ (p i)) = 0) → ∀ z : F,
        (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) → z ∉ artinGaloisDef_966 τ p →
          abelianHeightsDef_716 A B z (τ z) ≠ 0 →
          IsPrimeSpectrumIdealNormIdealExistsPred44 (artinGaloisDef_966 τ p) z ≤ ht z + ht (τ z) +
            ((∑ i, ht (z - p i)) + ht (abelianHeightsDef_716 A B z (τ z))) / 2 +
              ∑ ρ ∈ artinGaloisDef_966 τ p \ Finset.univ.image p, ht (z - ρ) + G g

def IsAbelianHeightsEqPred366 : Prop := ∀ G G', Lift G G' → PrimeSpectrumCardValStruct → IsSumExistsPred96 G'

def IsNatDegLePred20 (G : ℕ → ℕ) : Prop :=
  ∀ (g n : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), n ≤ g → A.natDegree ≤ n →
    B.natDegree ≤ n → MatrixLinearNs1500 g A → MatrixLinearNs1500 g B → ∀ z w : F,
      ht (abelianHeightsDef_716 A B z w) ≤ ht z + n * ht w + G g

def IsAbelianHeightsEqPred1184 : Prop :=
  ∀ G G', Lift G G' → IsLogHeightLogAbsNeZeroPred → MvpolyPolyFinrankStruct50 → IsNatDegLePred20 G'

def IsAbelianHeightsEqPred44 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], AbelianHeightsFieldNs2 g F → IsCardLePred54 F G g

def MatrixLinearNs1704 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 20 → F)
    (A B : F[X]), AbelianHeightsFieldNs2 g F → IsArtinGaloisExistsPred124 τ T → Function.Injective p → (∀ i, p i ∈ T) →
      (∀ i, ht (p i) ≤ g) → A.natDegree ≤ 10 → B.natDegree ≤ 10 → MatrixLinearNs1500 g A →
      MatrixLinearNs1500 g B → (∀ i, abelianHeightsDef_716 A B (p i) (τ (p i)) = 0) →
        ∀ z ∈ T, abelianHeightsDef_716 A B z (τ z) ≠ 0 → ht z ≤ G g

def IsAbelianHeightsEqPred558 : Prop :=
  ∀ G G', Lift G G' → IsAbelianHeightsEqPred44 G → IsSumExistsPred96 G → IsNatDegLePred20 G →
    MatrixLinearNs1704 G'

def IsNatDegExistsPred12 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (x y : Fin 20 → F), (∀ i, ht (x i) ≤ g) →
    (∀ i, ht (y i) ≤ g) → ∃ A B : F[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ 10 ∧ B.natDegree ≤ 10 ∧
      MatrixLinearNs1500 (G g) A ∧ MatrixLinearNs1500 (G g) B ∧ ∀ i, abelianHeightsDef_716 A B (x i) (y i) = 0

def IsAbelianHeightsEqPred544 : Prop := ∀ G G', Lift G G' → MatrixCardStruct14 → IsNatDegExistsPred12 G'

def PrimeStruct140 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), MatrixLinearNs1500 g A →
    MatrixLinearNs1500 g B → IsCoprime A B → ∀ w : F, A.eval w ≠ 0 →
      (max A.natDegree B.natDegree : ℕ) * ht w ≤ ht (B.eval w / A.eval w) + G g

def IsAbelianHeightsEqPred552 : Prop :=
  ∀ G G', Lift G G' → MvpolyPolyFinrankStruct50 → IsNatDegExistsPred20 G → PrimeStruct140 G'

def IsInjExistsPred2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 20 → F),
    AbelianHeightsFieldNs2 g F → IsArtinGaloisExistsPred124 τ T → Function.Injective p → (∀ i, p i ∈ T) →
      (∀ i, ht (p i) ≤ g) → (∀ z ∈ T, ht z ≤ G g) ∨ ∃ α β γ δ : F,
        (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) ∧
        (∃ e : Fin 3 ↪ Fin 20, ∀ k, abelianHeightsDef_602 α β γ δ (p (e k)) (τ (p (e k))) = 0) ∧
          ∀ z ∈ T, abelianHeightsDef_602 α β γ δ z (τ z) ≠ 0 → ht z ≤ G g

def IsAbelianHeightsEqPred892 : Prop :=
  ∀ G G', Lift G G' → CoeffNatDegAbsStruct → IsNatDegExistsPred12 G → MatrixLinearNs1704 G →
    PrimeStruct140 G → CombinatoricsGraphNs954 G → IsAbelianHeightsNeZeroPred96 G → IsInjExistsPred2 G'

def IsAbelianHeightsExistsPred176 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (w : ℂ), IsNormExistsPred32 S → 0 ∈ S → 1 ∈ S → w ∈ S →
    w.im ≠ 0 → AbelianHeightsFieldNs g w 0 → AbelianHeightsFieldNs g w 1 →
      ∃ (F : Type) (_ : Field F) (_ : NumberField F) (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
        AbelianHeightsFieldNs2 (G g) F ∧ (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) ∧ S ⊆ Set.range φ ∧
          ∀ x, AbelianHeightsFieldNs g (φ x) 0 → AbelianHeightsFieldNs g (φ x) 1 → ht x ≤ G g

def IsAbelianHeightsEqPred110 : Prop := ∀ G G', Lift G G' → AbelianHeightsStruct112 → IsAbelianHeightsExistsPred176 G'

def AbelianHeightsStruct16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
    (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) → ∀ (b : ℕ) (x y : F), ht x ≤ b → ht y ≤ b →
      (∃ t : ℚ, dist (φ x) (φ y) = t) → AbelianHeightsFieldNs (3 ^ (2 * b + 1)) (φ x) (φ y)

def IsAbelianHeightsEqPred702 : Prop := AbelianHeightsStruct112 → AbelianHeightsStruct16

def IsAbelianHeightsExistsPred42 : Prop :=
  ∀ α β γ δ u₀ u₁ : ℂ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) → u₀ ≠ u₁ →
    abelianHeightsDef_602 α β γ δ u₀ (starRingEnd ℂ u₀) = 0 → abelianHeightsDef_602 α β γ δ u₁ (starRingEnd ℂ u₁) = 0 →
      ∃ Γ, CoreArithmeticNs3112 Γ ∧ ∀ u, abelianHeightsDef_602 α β γ δ u (starRingEnd ℂ u) = 0 → u ∈ Γ

def IsAbelianHeightsNeZeroPred30 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), IsNormExistsPred32 S → CombinatoricsGraphNs176 g S p →
    p 0 = 0 → p 1 = 1 → (p 2).im ≠ 0 → IsAbelianHeightsExistsPred292 (G g) S p

def IsAbelianHeightsEqPred808 : Prop :=
  ∀ G G', Lift G G' → AbelianHeightsStruct16 → IsAbelianHeightsExistsPred42 → IsAbelianHeightsExistsPred176 G →
    IsInjExistsPred2 G → IsAbelianHeightsNeZeroPred30 G'

def IsAbelianHeightsEqPred324 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), IsNormExistsPred32 S → CombinatoricsGraphNs176 g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} → IsAbelianHeightsExistsPred292 (G g) S p

def IsAbelianHeightsEqPred748 : Prop := ∀ G G', Lift G G' → IsAbelianHeightsNeZeroPred30 G → IsAbelianHeightsEqPred324 G'

def IsNcardExistsPred40 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), IsNormExistsPred32 S → CombinatoricsGraphNs176 g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} →
      (∃ Γ, CoreArithmeticNs3112 Γ ∧ (S \ Γ).encard ≤ 4) ∨ TensorLiouvilleNs52 (G g) S p

def IsAbelianHeightsEqPred506 : Prop :=
  ∀ G G', Lift G G' → IsAbelianHeightsExistsPred44 G → IsAbelianHeightsNeZeroPred6 G → IsAbelianHeightsLtPred2 G →
    IsAbelianHeightsEqPred324 G → IsNcardExistsPred40 G'

def IsNcardExistsPred46 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), IsNormExistsPred32 S → CombinatoricsGraphNs176 g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} →
      (∃ Γ, CoreArithmeticNs3112 Γ ∧ (S \ Γ).encard ≤ 4 ∧ TensorLiouvilleNs52 (G g) (S \ Γ) p) ∨
        TensorLiouvilleNs52 (G g) S p

def IsAbelianHeightsEqPred168 : Prop :=
  ∀ G G', Lift G G' → IsAbelianHeightsExistsPred44 G → IsAbelianHeightsNeZeroPred6 G → IsAbelianHeightsLtPred2 G →
    IsAbelianHeightsEqPred324 G → IsNcardExistsPred46 G'

def IsAbelianHeightsEqPred932 : Prop := ∀ G, IsNcardExistsPred46 G → CoreArithmeticFieldNs34 G

def IsAbelianHeightsEqPred1042 : Prop :=
  ∀ G, (IsAbelianHeightsNeZeroPred6 G → CoreArithmeticFieldNs8 G) ∧ (IsAbelianHeightsLtPred2 G → CoreArithmeticFieldNs4 G)

def IsAbelianHeightsEqPred656 : Prop :=
  ∀ G, (IsAbelianHeightsEqPred324 G → CoreArithmeticFieldNs14 G) ∧
    (IsNcardExistsPred40 G → CoreArithmeticFieldNs38 G)

def IsAbelianHeightsEqPred1004 : Prop := ∀ G G', Lift G G' → CoreArithmeticFieldNs38 G → CoreArithmeticFieldNs18 G'

def IsAbelianHeightsEqPred200 : Prop :=
  ∀ G G', Lift G G' → CoreArithmeticFieldNs18 G → CoreArithmeticFieldNs28 G'

def IsAbelianHeightsEqPred1178 : Prop :=
  ∀ G G', Lift G G' → CoreArithmeticFieldNs18 G → CoreArithmeticFieldNs26 G'

end Corollaries.AbelianHeightsNs156
