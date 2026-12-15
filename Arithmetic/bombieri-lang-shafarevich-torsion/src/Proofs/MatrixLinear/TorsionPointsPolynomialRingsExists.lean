import Proofs.CoreArithmetic.TorsionPointsCoreArithmeticNs2548

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open Matrix Module
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 SchemesCurvesNs244 ConvexMeasureNs1494)
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10)
open CoreArithmeticNs1418 (ContainsSpecialLinear)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsPolynomialRingsExistsPred32 : Prop := (∀ x, x ∈ CoreArithmeticNs2548 ↔ ∀ (N N' : ℕ+) (m : ℤ), (N : ℕ) ∣ N' → x N' = m → x N = m) ∧
  (∀ (m : ℤ) (x : CoreArithmeticNs2548), m ≠ 0 → m • x = 0 → x = 0) ∧ (∀ (n : ℕ+) (x : CoreArithmeticNs2548), x.1 n = 0 ↔ ∃ y, x = (n : ℕ) • y) ∧
  (∀ (a b : ℤ) (x : CoreArithmeticNs2548), a • x = b → a ∣ b) ∧ ∀ x : CoreArithmeticNs2548, (∀ n, IsUnit (x.1 n)) → IsUnit x
def AbelianHeightsNs446 : Prop := CoreArithmeticNs6 fun {Γ ι κ} _ _ _ _ _ L L' => (∀ Δ, IsSaturated (Hom L L' Δ)) ∧ CoreArithmeticNs2436 L L ∧
  (CoreArithmeticNs2436 L L' → CoreArithmeticNs2436 L' L ∧ (∀ L₁ : WittSubspaceNs1120 Γ ι, CoreArithmeticNs2436 L₁ L → CoreArithmeticNs2436 L₁ L') ∧ ∀ χ, MatrixLinearNs2040 χ L' → MatrixLinearNs2040 χ L) ∧
  (∀ (L₁ : WittSubspaceNs1120 Γ ι) (L₁' : WittSubspaceNs1120 Γ κ), CoreArithmeticNs2436 L₁ L → CoreArithmeticNs2436 L₁' L' → CoreArithmeticNs2436 (L₁.core_arithmetic_prop_lem_8 L₁') (L.core_arithmetic_prop_lem_8 L')) ∧
  ∀ χ E E', MatrixLinearNs92 χ L E → MatrixLinearNs92 χ L' E' → MatrixLinearNs92 χ (L.core_arithmetic_prop_lem_8 L') (fromBlocks E 0 0 E')
def MatrixLinearPowNs : Prop := CoreArithmeticNs6 fun L L' => (CoreArithmeticNs2436 L L' → ArtinGaloisNs1668 L' L' → ArtinGaloisNs1668 L L) ∧
  (ArtinGaloisNs1668 L L → ArtinGaloisNs1668 L L' → ArtinGaloisNs1668 L' L → ArtinGaloisNs1668 L' L' → ArtinGaloisNs1668 (L.core_arithmetic_prop_lem_8 L') (L.core_arithmetic_prop_lem_8 L')) ∧
  ∀ (μ : Type) [Fintype μ] [DecidableEq μ], (ArtinGaloisNs1668 L L → ArtinGaloisNs1668 (L.pow μ) (L.pow μ)) ∧ ∀ χ, MatrixLinearNs2040 χ L → MatrixLinearNs2040 χ (L.pow μ)
def IsMatrixLinearEqZeroPred12 : Prop := One fun L => ∀ χ E Δ, MatrixLinearNs92 χ L E → MatrixLinearNs42 (L.jᵀ * IsAbsPropPred2 ℝ E) (Hom L L Δ) ∧
  ∀ y ∈ Hom L L Δ, (∀ z ∈ Hom L L Δ, (y * z).trace = 0) → y = 0
def SurjCardStruct : Prop := One fun {_ ι} _ _ _ L => ∀ χ N Δ, MatrixLinearNs2040 χ L → ArtinGaloisNs1668 L L → Proj (Hom L L ⊥) N →
  ∃ m ≤ 4 ^ (card ι * card ι), Proj (Hom L L Δ) (m * N)
def IsZmodIffPred2 : Prop := One fun {Γ ι} _ _ _ L => ∀ n H, Stab L n H → ∃ L₁ : WittSubspaceNs1120 Γ ι, ∃ T ∈ Hom L₁ L ⊤, ∃ T' ∈ Hom L L₁ ⊤,
  T' * T = (n : ℕ) • 1 ∧ T * T' = (n : ℕ) • 1 ∧ ∀ m : ι → ℤ, (fun i => (m i : ZMod n)) ∈ H ↔ ∃ q, m = T *ᵥ q
def PolynomialRingsNs954 : Prop := One fun L => ∀ Δ X, Full L Δ X → MatrixLinearFormNs L Δ X
def IsMatrixLinearEqPred4 : Prop := CoreArithmeticNs6 fun L L' => ∀ χ X, MatrixLinearNs2040 χ L → MatrixLinearNs2040 χ L' → MatrixLinearFormNs (L.core_arithmetic_prop_lem_8 L') ⊤ X → CoreArithmeticNs1952 L L' X
def IsMvpolyPolyTotDegExistsPred32 : Prop := One fun L => ∀ χ X, MatrixLinearNs2040 χ L → MatrixLinearFormNs (L.core_arithmetic_prop_lem_8 L) ⊤ X → MatrixLinearGenNs L X
def IsFinrankNcardAbsLePred8 : Prop := One fun L => ∀ c X, L.j * L.j = -1 → MatrixLinearFormNs (L.core_arithmetic_prop_lem_8 (L.IsPolynomialRingsExistsPred102 c)) ⊥ X → WittSubspaceNs24 L c X
def IsMatrixLinearEqPred912 : Prop := One fun {Γ ι} _ _ _ L => ∀ X, (∀ L₁ : WittSubspaceNs1120 Γ ι, CoreArithmeticNs2436 L₁ L → MatrixLinearNs62 L L₁ ⊤ X) → Sub L X
def CoreArithmeticNs3016 : Prop := One fun {_ ι} _ _ _ L => ∀ X, Sub (L.pow ι) X → TensorLiouvilleNs146 L X

def MatrixStruct50 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ), Q.PosDef → ∃ (γ : GL ι ℤ) (w : ι → ℝ),
  ConvexMeasureNs1494 (1 / (card ι + 1).factorial) ((IsAbsPropPred2 ℝ γ.1)ᵀ * Q * IsAbsPropPred2 ℝ γ.1) w
def MatrixStruct104 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R N : ℕ) (c : ℝ) (Q : Matrix ι ι ℝ) (w : ι → ℝ)
  (U : AddSubgroup (Matrix ι ι ℤ)), ContainsSpecialLinear R → card ι ≤ R → 0 < c → c⁻¹ ≤ R → ConvexMeasureNs1494 c Q w → MatrixLinearNs42 Q U → Proj U N →
    ConvexMeasurePermNs (tensorPower 12 R N) (U : Set (Matrix ι ι ℤ))
def IsArtinGaloisExistsPred504 : Prop := One fun {Γ ι} _ _ _ L => ∀ χ, MatrixLinearNs2040 χ L → ∃ (γ : GL ι ℤ) (L₁ : WittSubspaceNs1120 Γ ι) (E : _) (w : _),
  γ.1 ∈ Hom L₁ L ⊤ ∧ γ⁻¹.1 ∈ Hom L L₁ ⊤ ∧ MatrixLinearNs92 χ L₁ E ∧ ConvexMeasureNs1494 (1 / (card ι + 1).factorial) (L₁.jᵀ * IsAbsPropPred2 ℝ E) w
def IsCardExistsPred134 : Prop := CoreArithmeticNs6 fun {_ ι κ} _ _ _ _ _ L L' => ∀ (R N : ℕ) (c : ℝ) χ E E' w w' Δ, ContainsSpecialLinear R → card ι + card κ ≤ R →
  0 < c → c⁻¹ ≤ R → MatrixLinearNs92 χ L E → MatrixLinearNs92 χ L' E' → ConvexMeasureNs1494 c (L.jᵀ * IsAbsPropPred2 ℝ E) w → ConvexMeasureNs1494 c (L'.jᵀ * IsAbsPropPred2 ℝ E') w' →
    Proj (Hom (L.core_arithmetic_prop_lem_8 L') (L.core_arithmetic_prop_lem_8 L') Δ) N → ConvexMeasurePermNs (tensorPower 12 R N) (Hom L L' Δ : Set (Matrix κ ι ℤ))
def PolynomialRingsNs1888 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (R X : ℕ)
  (U : AddSubgroup (Matrix κ ι ℤ)), ContainsSpecialLinear R → card ι + card κ ≤ R → ConvexMeasurePermNs X (U : Set (Matrix κ ι ℤ)) →
    (∃ a ∈ U, ∃ δ, AbelianHeightsNs216 a δ) → ∃ a ∈ U, ∃ δ ≤ tensorPower 1 R X, ∃ a' : Matrix ι κ ℤ, 0 < δ ∧ a' * a = δ • 1 ∧
      ∀ i j, |a i j| ≤ tensorPower 1 R X ∧ |a' j i| ≤ tensorPower 1 R X
def CardStruct2 : Prop := CoreArithmeticNs6 fun {_ ι κ} _ _ _ _ _ L L' => ∀ R X χ Δ, ContainsSpecialLinear R → card ι + card κ ≤ R → MatrixLinearNs2040 χ L → MatrixLinearNs2040 χ L' →
  Full (L.core_arithmetic_prop_lem_8 L') Δ X → MatrixLinearNs62 L L' Δ (tensorPower 16 R X)
def IsMatrixLinearEqPred1560 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (Q : Matrix ι ι ℝ) (O : Subring (Matrix ι ι ℤ)),
  ContainsSpecialLinear R → card ι ≤ R → Q.PosDef → MatrixLinearNs42 Q O.toAddSubgroup → ConvexMeasurePermNs X (O : Set (Matrix ι ι ℤ)) → Order (tensorPower 2 R X) O
def IsContNormAbsExistsPred : Prop := One fun {_ ι} _ _ _ L => ∀ R X χ Δ, ContainsSpecialLinear R → card ι ≤ R → MatrixLinearNs2040 χ L → Full L Δ X → CoreArithmeticNs28 L Δ (tensorPower 16 R X)
def TensorLiouvilleNs22 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ), ContainsSpecialLinear R → card ι ≤ R →
  {O : Subring (Matrix ι ι ℤ) | ConvexMeasurePermNs X (O : Set (Matrix ι ι ℤ)) ∧ IsSaturated O.toAddSubgroup}.encard ≤ tensorPower 1 R X ∧
    {x : LieSubalgebra ℚ (Matrix ι ι ℚ) × Matrix ι ι ℤ | SchemesCurvesNs262 X x}.encard ≤ tensorPower 1 R X
def IsMvpolyPolySumExistsPred10 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P : Matrix (Fin g) ι ℂ) j j₁ (γ : GL ι ℤ), LinearRecurrenceNs4 Λ P j →
  IsAbsPropPred2 ℝ γ.1 * j₁ = j * IsAbsPropPred2 ℝ γ.1 → LinearRecurrenceNs4 Λ (P * IsAbsPropPred2 ℂ γ.1) j₁
def CoreArithmeticNs938 : Prop := (∀ a b c R X Y, ContainsSpecialLinear R → a < c → b < c → X ≤ tensorPower b R Y → tensorPower a R X ≤ tensorPower c R Y) ∧
  (∀ a R X, ContainsSpecialLinear R → X ≤ tensorPower a R X ∧ tensorPower a (CoreArithmeticNs1418.E 1 R) X = tensorPower (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ tensorPower 1 R X ∧ X ^ n ≤ tensorPower 1 R X ∧ (CoreArithmeticNs1418.E 1 R * X * (CoreArithmeticNs1418.E 1 R * X)) ^ 2 ≤ tensorPower 2 R X) ∧
  ∀ g, ∃ R, Sc (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → tensorPower 99 R d ≤ bound g d

def IsArtinGaloisExistsPred522 : Prop := ∀ h R (k : AlgClosureLoc10) (τ : ArtinGaloisNs1088 h), Sc h R → FiniteDimensional ℚ k → Over k τ →
  ∃ (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint h) (𝔥 : MatrixLinearNs2372.Lie h), MatrixLinearNs2372.CombinatoricsGraphNs10 (1 / MatrixLinearNs2372.N.zmodZmodDef h) (MatrixLinearNs2372.arithmeticAction γ.1 τ) ∧ MatrixLinearNs2372.MatrixLinearNs1854.IsArtinGaloisMemPred 𝔥 (MatrixLinearNs2372.arithmeticAction γ.1 τ) ∧
    MatrixLinearNs790.ConvexMeasurePermNs (MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_le_lem_32 𝔥) (tensorPower 16 R (finrank ℚ k))
def MvpolyPolyStruct108 : Prop := ∀ h R X (τ : ArtinGaloisNs1088 h) (U : Submodule ℚ (AbelianHeightsNs14 h ℚ)), ContainsSpecialLinear R → 4 * h ≤ R → τ ∈ absDef_314 h →
  (∀ z ∈ U, MatrixLinearNs2372.PolynomialRingsNs660 z ∧ artinGaloisDef_132 τ * MatrixLinearNs2372.toR z = MatrixLinearNs2372.toR z * artinGaloisDef_132 τ) → MatrixLinearNs790.ConvexMeasurePermNs (U : Set (AbelianHeightsNs14 h ℚ)) (X : ℕ) →
    MatrixLinearNs790.ConvexMeasurePermNs {z | z ∈ U ∧ (artinGaloisDef_132 τ * MatrixLinearNs2372.toR z).trace = 0} (tensorPower 5 R X)
def IsCoreArithmeticLePred84 : Prop := ∀ h R X (τ : ArtinGaloisNs1088 h) 𝔥, ContainsSpecialLinear R → 4 * h ≤ R → MatrixLinearNs2372.MatrixLinearNs1854.IsArtinGaloisMemPred 𝔥 τ → MatrixLinearNs790.ConvexMeasurePermNs (MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_le_lem_32 𝔥) (X : ℕ) →
  MatrixLinearNs790.ConvexMeasurePermNs (MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_le_lem_32 (MatrixLinearNs2372.submoduleDef_14 τ)) (tensorPower 9 R X)
def MatrixStruct20 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : ArtinGaloisNs1088 h) (j : Matrix ι ι ℝ), ContainsSpecialLinear R → 4 * h ≤ R →
  CoreArithmeticNs638 j τ → τ ∈ absDef_314 h → (∀ γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint h, CoreArithmeticNs638 j (MatrixLinearNs2372.arithmeticAction γ.1 τ)) ∧ (Core τ X → ∃ N ≤ tensorPower 4 R X,
    Proj (Hom (.matrixMatrixDef_216 j) (.matrixMatrixDef_216 j) ⊥) N ∧
      Proj (Hom ((WittSubspaceNs1120.matrixMatrixDef_216 j).core_arithmetic_prop_lem_8 (.matrixMatrixDef_216 (-artinGaloisDef_132 τ))) ((WittSubspaceNs1120.matrixMatrixDef_216 j).core_arithmetic_prop_lem_8 (.matrixMatrixDef_216 (-artinGaloisDef_132 τ))) ⊥) N)
def MatrixStruct88 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (j : Matrix ι ι ℝ)
  (j' : Matrix κ κ ℝ) (a : Matrix κ ι ℤ) (a' : Matrix ι κ ℤ) (δ : ℕ), 0 < δ → a' * a = δ • 1 →
    IsAbsPropPred2 ℝ a * j = j' * IsAbsPropPred2 ℝ a → ∀ y, y ∈ submoduleMatrixAbsDef j ↔ ∃ x ∈ submoduleMatrixAbsDef j', y = IsAbsPropPred2 ℚ a' * x * IsAbsPropPred2 ℚ a
def MatrixStruct14 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : ArtinGaloisNs1088 h) (j : Matrix ι ι ℝ), Sc h R →
  CoreArithmeticNs638 j τ → Core τ X → CoreArithmeticNs2628 j (tensorPower 24 R X)

def IsMatrixLinearEqPred62 : Prop := ∀ (k : AlgClosureLoc10) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : WittSubspaceNs1120 (SchemesCurvesNs450 k) ι)
  (L' : WittSubspaceNs1120 (SchemesCurvesNs450 k) κ), MatrixLinearNs2044 k L → MatrixLinearNs2044 k L' → MatrixLinearNs2044 k (L.core_arithmetic_prop_lem_8 L')
def IsMatrixLinearEqPred32 : Prop := ∀ (k : AlgClosureLoc10) (ι : Type) [Fintype ι] [DecidableEq ι] (L : WittSubspaceNs1120 (SchemesCurvesNs450 k) ι) c, IsCoreArithmeticEqPred1126 c → MatrixLinearNs2044 k L →
  MatrixLinearNs2044 k (L.IsPolynomialRingsExistsPred102 c)
def IsMatrixLinearEqPred972 : Prop := ∀ (k : AlgClosureLoc10) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : WittSubspaceNs1120 (SchemesCurvesNs450 k) ι),
  (∀ L' : WittSubspaceNs1120 (SchemesCurvesNs450 k) κ, CoreArithmeticNs2436 L' L → MatrixLinearNs2044 k L → MatrixLinearNs2044 k L') ∧ (MatrixLinearNs2044 k L → MatrixLinearNs2044 k (L.pow κ))
def IsAbelianHeightsEqPred454 : Prop := ∀ (k : AlgClosureLoc10) (ι : Type) [Fintype ι] [DecidableEq ι] (L : WittSubspaceNs1120 (SchemesCurvesNs450 k) ι), MatrixLinearNs2044 k L →
  ∃ τ : ArtinGaloisNs1088 (4 * card ι), Over k τ ∧ CoreArithmeticNs638 L.j τ
def IsPolyDiscrFinrankExistsPred2 : Prop := ∀ k₁ k₂ : AlgClosureLoc10, FiniteDimensional ℚ k₁ → FiniteDimensional ℚ k₂ → ∃ k : AlgClosureLoc10, k₁ ≤ k ∧ k₂ ≤ k ∧
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ (finrank ℚ k₁ * finrank ℚ k₂) ^ 2 ∧ ∃ c : SchemesCurvesNs450 k →* SchemesCurvesNs450 k, IsCoreArithmeticEqPred1126 c

def IsArtinGaloisExistsPred476 : Prop := CoreArithmeticNs6 fun {Γ ι κ} _ _ _ _ _ L L' => ∀ (g R : ℕ) (k : AlgClosureLoc10) (r : SchemesCurvesNs450 k →* Γ) c χ, card ι ≤ 2 * g →
  card κ ≤ 2 * g → Sc (32 * (g + 1) ^ 2) R → FiniteDimensional ℚ k → IsCoreArithmeticEqPred1126 c → CoreArithmeticNs3170 k r χ L → CoreArithmeticNs3170 k r χ L' →
    ArtinGaloisNs1668 L L' → ArtinGaloisNs1668 L' L → CoreArithmeticNs66 L L' r c (tensorPower 60 R (finrank ℚ k))

end TorsionPoints
