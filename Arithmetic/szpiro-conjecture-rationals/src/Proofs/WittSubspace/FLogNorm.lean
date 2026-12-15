import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFrames

noncomputable section
namespace Arithmetic2.F
open NumberField Module Arithmetic2.WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

def logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def idealNormIdealLogDef_2 {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def IsSuppAbsLePred {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2
def wittSubspaceDef_320 (z : ℂ) : ℂ := 4 * z / (1 + z) ^ 2

def abelianHeightsDef_740 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3
def wittSubspaceDef_370 (d r : ℕ) : ℕ := 100 * (abelianHeightsDef_740 d + (d + 1) * r ^ 4)

def WittSubspaceStruct226 : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ discrLogAbsDef_6 F

def IsMvpolyPolyLePred26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y ∧ logHeightFinrankDef_2 (x + y) ≤ max (logHeightFinrankDef_2 x) (logHeightFinrankDef_2 y) + 1 ∧ logHeightFinrankDef_2 (-x) = logHeightFinrankDef_2 x ∧ 0 ≤ logHeightFinrankDef_2 x ∧
  (y ≠ 0 → logHeightFinrankDef_2 x ≤ logHeightFinrankDef_2 (x * y) + ((finrank ℚ F : ℝ) - 1) * logHeightFinrankDef_2 y) ∧
  (x ≠ 0 → 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * logHeightFinrankDef_2 x) ∧ (x ≠ 0 → y ≠ 0 → logNorm (x * y) = logNorm x + logNorm y) ∧
  ∀ n : ℤ, logHeightFinrankDef_2 (n : 𝓞 F) = artinGaloisDef n ∧ logNorm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def InfPlaceIdealNormIdealStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (discrLogAbsDef_6 F) * t w

def InfPlaceIdealNormIdealStruct22 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * AbcStatement.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    logNorm c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def InfPlaceIdealNormIdealStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F) (B : ℝ), 0 ≤ B →
  (∀ w : InfinitePlace F, w X ≤ Real.exp B) → ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧
    logHeightFinrankDef_2 c ≤ AbcStatement.ht X + discrLogAbsDef_6 F ∧ logHeightFinrankDef_2 a ≤ AbcStatement.ht X + discrLogAbsDef_6 F + B ∧ logHeightFinrankDef_2 (c - a) ≤ AbcStatement.ht X + discrLogAbsDef_6 F + B + 1 ∧
    finrank ℚ F * (AbcStatement.ht X - B) ≤ logNorm c ∧ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * discrLogAbsDef_6 F

def IsCoprimeSeparableNatDegExistsPred : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), a ≠ 0 → c ≠ 0 → c - a ≠ 0 →
  idealNormIdealLogDef_2 (Ideal.span {a}) + idealNormIdealLogDef_2 (Ideal.span {c - a}) + idealNormIdealLogDef_2 (Ideal.span {c}) ≤
    finrank ℚ F * AbcStatement.logarithmicRadical ((a : F) / c) + 3 * Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ)

def IsLogCoprimeSumExistsPred : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - idealNormIdealLogDef_2 I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)

def MatrixLinearNs30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y₂ : 𝓞 F), n ≠ 0 ∧
    Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * discrLogAbsDef_6 F ∧ (n : 𝓞 F) * y = (∏ j, u j ^ ex r j) * y₂ ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → logHeightFinrankDef_2 (∏ j, u j ^ k j) ≤ logHeightFinrankDef_2 y + (r : ℝ) ^ 4 * discrLogAbsDef_6 F) ∧
    (1 - 2 / (r : ℝ)) * logNorm y - idealNormIdealLogDef_2 (Ideal.span {y}) ≤ logNorm (∏ j, u j ^ (ex r j - 1))

def FinrankLogAbsStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * discrLogAbsDef_6 F ∧
    logHeightFinrankDef_2 (y * ζ ^ r) ≤ logNorm y / finrank ℚ F + r * discrLogAbsDef_6 F ∧ logHeightFinrankDef_2 α ≤ logHeightFinrankDef_2 y / r + finrank ℚ F * discrLogAbsDef_6 F

def IdealNormIdealFinrankStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
    Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) + abelianHeightsDef_740 (finrank ℚ F) * discrLogAbsDef_6 F ∧
    logHeightFinrankDef_2 s ≤ finrank ℚ F * logHeightFinrankDef_2 c + abelianHeightsDef_740 (finrank ℚ F) * discrLogAbsDef_6 F

def IsLogLePred30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  AbcStatement.ht (y + 1) ≤ AbcStatement.ht y + Real.log 2 ∧ AbcStatement.ht (2 * y) ≤ AbcStatement.ht y + Real.log 2 ∧
  AbcStatement.ht y⁻¹ = AbcStatement.ht y ∧ AbcStatement.ht (y ^ 2) = 2 * AbcStatement.ht y ∧ AbcStatement.ht (-y) = AbcStatement.ht y

def WittSubspaceStruct222 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ -1 →
  2 * AbcStatement.ht X - 5 ≤ AbcStatement.ht (IsSuppAbsLePred X) ∧ AbcStatement.ht (IsSuppAbsLePred X) ≤ 2 * AbcStatement.ht X + 5

def WittSubspaceStruct242 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ 0 → X ≠ 1 → X ≠ -1 →
  AbcStatement.logarithmicRadical (IsSuppAbsLePred X) ≤ AbcStatement.logarithmicRadical X + AbcStatement.ht X + 2

def IsNormLePred24 : Prop := ∀ (d : ℕ) (z : ℂ) (i j : ℕ), i < j → j ≤ i + d → (2 : ℝ) * 16 ^ d < ‖wittSubspaceDef_320^[i] z‖ →
  ‖wittSubspaceDef_320^[j] z‖ ≤ (2 : ℝ) * 16 ^ d

def Bounded2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
  AbcStatement.logarithmicRadical x ≤ (1 - δ) * AbcStatement.ht x → 5 ≤ AbcStatement.ht x →
  ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
    AbcStatement.ht x ≤ AbcStatement.ht X ∧
    δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X

def CoreArithmeticNs2822 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F),
  X ≠ 0 → X ≠ 1 → (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) →
  δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X →
  (wittSubspaceDef_370 (finrank ℚ F) r : ℝ) * discrLogAbsDef_6 F ≤ AbcStatement.ht X →
  ∃ z : ArtinGaloisFramesNs r → 𝓞 F, MatrixLinearNs1232 (finrank ℚ F) r δ (AbcStatement.ht X) (wittSubspaceDef_370 (finrank ℚ F) r * discrLogAbsDef_6 F) z

def IsWittSubspaceEqPred1098 : Prop := IsLogLePred30 → WittSubspaceStruct222
def IsWittSubspaceEqPred1540 : Prop := WittSubspaceStruct222 → WittSubspaceStruct242 → IsNormLePred24 → Bounded2
def IsWittSubspaceEqPred838 : Prop := InfPlaceIdealNormIdealStruct2 → InfPlaceIdealNormIdealStruct22 → IsMvpolyPolyLePred26 → InfPlaceIdealNormIdealStruct4
def IsWittSubspaceEqPred1406 : Prop := IsLogCoprimeSumExistsPred → InfPlaceIdealNormIdealStruct2 → IsMvpolyPolyLePred26 → MatrixLinearNs30
def IsWittSubspaceEqPred860 : Prop := InfPlaceIdealNormIdealStruct2 → IsMvpolyPolyLePred26 → FinrankLogAbsStruct

end Arithmetic2.F
