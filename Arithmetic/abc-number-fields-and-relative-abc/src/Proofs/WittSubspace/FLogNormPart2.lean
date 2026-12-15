import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart3

noncomputable section
namespace Arithmetic2.F
open NumberField Module Arithmetic2.WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

def logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def idealNormIdealLogDef_2 {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def IsMvpolyPolyLePred26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y ∧ logHeightFinrankDef_2 (x + y) ≤ max (logHeightFinrankDef_2 x) (logHeightFinrankDef_2 y) + 1 ∧ logHeightFinrankDef_2 (-x) = logHeightFinrankDef_2 x ∧ 0 ≤ logHeightFinrankDef_2 x ∧
  (y ≠ 0 → logHeightFinrankDef_2 x ≤ logHeightFinrankDef_2 (x * y) + ((finrank ℚ F : ℝ) - 1) * logHeightFinrankDef_2 y) ∧
  (x ≠ 0 → 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * logHeightFinrankDef_2 x) ∧
      (x ≠ 0 → y ≠ 0 → logNorm (x * y) = logNorm x + logNorm y) ∧
  ∀ n : ℤ, logHeightFinrankDef_2 (n : 𝓞 F) = artinGaloisDef n ∧ logNorm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def InfPlaceIdealNormIdealStruct22 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * AbcStatement.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    logNorm c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def IsLogCoprimeSumExistsPred : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I :
    Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - idealNormIdealLogDef_2 I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)

def IsLogLePred30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  AbcStatement.ht (y + 1) ≤ AbcStatement.ht y + Real.log 2 ∧ AbcStatement.ht (2 * y) ≤ AbcStatement.ht y + Real.log 2 ∧
  AbcStatement.ht y⁻¹ = AbcStatement.ht y ∧ AbcStatement.ht (y ^ 2) = 2 * AbcStatement.ht y ∧ AbcStatement.ht (-y) = AbcStatement.ht y

end Arithmetic2.F
