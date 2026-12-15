module
public import Proofs.AbelianHeights.CorollariesLogHeightFinrankPart2
public import Proofs.ArtinGalois.CorollariesFinrankExistsPred32

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Module Height

def IsLogHeightDiscrFinrankLePred6 (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) →
      IntermediateField.adjoin ℚ S = ⊤ → Real.log |(discr F : ℝ)| ≤ C d * J

def IsFinrankNeZeroPred2 (g : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x : F, x ≠ 0 → ¬ IsOfFinOrder x → 1 / (g d : ℝ) ≤ ht x

def IsFinrankNeZeroPred6 (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, IntermediateField.adjoin ℚ {a, b, x, y} = ⊤ → a ≠ 0 → b ≠ 0 → ∀ n : ℕ,
      C d * (1 + ht a + ht b) ≤ n → a * x ^ n + b * y ^ n = 1 →
        x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def IsFinrankNeZeroPred4 (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, a ≠ 0 → b ≠ 0 → ∀ n : ℕ, C d * (1 + ht a + ht b) ≤ n →
      a * x ^ n + b * y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def IsFinrankEqZeroPred2 (N : ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, N d ≤ n → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x y : F, x ^ n + y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def sumDef_58 (B : ℕ → ℕ → ℕ) (d : ℕ) : ℕ :=
  (d + 1) * (∑ e ∈ Finset.range (d + 1), B e 1 + 1)

def sumDef_84 (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ e ∈ Finset.range (d + 1), (A e 0 + C e)

def artinGaloisDef_1132 (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) : ℕ :=
  2 * (5 + sumDef_84 A C d + sumDef_84 A C d * sumDef_84 A C d * d)

def artinGaloisDef_1456 (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ) (d : ℕ) : ℕ :=
  artinGaloisDef_1132 A C d * g d + artinGaloisDef_1132 A C d + 1

def IsArtinGaloisEqPred742 : Prop := IsFinrankNeZeroPred2 (sumDef_58 abelianHeightsDef_456)

def IsArtinGaloisEqPred282 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), (∀ d n : ℕ, ArtinGaloisNs1958 d (1 / (n + 1)) (A d n)) →
    IsLogHeightDiscrFinrankLePred6 C →
      IsFinrankNeZeroPred4 (artinGaloisDef_1456 A C (sumDef_58 abelianHeightsDef_456))

def IsArtinGaloisEqPred48 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), (∀ d n : ℕ, ArtinGaloisNs1958 d (1 / (n + 1)) (A d n)) →
    IsLogHeightDiscrFinrankLePred6 C →
      IsFinrankEqZeroPred2 (artinGaloisDef_1456 A C (sumDef_58 abelianHeightsDef_456))

def IsComputableEqPred62 : Prop :=
  Computable (sumDef_58 abelianHeightsDef_456) ∧
    ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), Computable₂ A → Computable C →
      Computable (artinGaloisDef_1456 A C (sumDef_58 abelianHeightsDef_456))

def IsArtinGaloisEqPred1238 : Prop :=
  ∀ B : ℕ → ℕ → ℕ, IsLogHeightFinrankNcardLePred B → IsFinrankNeZeroPred2 (sumDef_58 B)

def IsArtinGaloisLtPred12 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ), (∀ d, 0 < g d) → PrimeSpectrumValSumStruct2 →
    IsLogHeightDiscrFinrankLePred6 C → IsFinrankNeZeroPred2 g → (∀ d n : ℕ, ArtinGaloisNs1958 d (1 / (n + 1)) (A d n)) →
      IsFinrankNeZeroPred6 (artinGaloisDef_1456 A C g)

def IsArtinGaloisEqPred408 : Prop :=
  ∀ C : ℕ → ℕ, ArtinGaloisStruct132 → IsFinrankNeZeroPred6 C → IsFinrankNeZeroPred4 C

def IsArtinGaloisEqPred8 : Prop :=
  ∀ C : ℕ → ℕ, IsFinrankNeZeroPred6 C → IsFinrankEqZeroPred2 C

end Corollaries
