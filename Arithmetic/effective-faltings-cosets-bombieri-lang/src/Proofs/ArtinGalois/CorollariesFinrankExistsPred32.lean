module
public import Proofs.AbelianHeights.AbcStatementNaturalRadical
public import Proofs.AbelianHeights.AbelianHeightsNs460AbelianHeights2

@[expose] public section

namespace Corollaries

open AbcStatement NumberField IsDedekindDomain Module

def IsFinrankExistsPred32 : Prop :=
  ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x : F, x ≠ 0 → ¬ IsOfFinOrder x → c ≤ ht x

def IsArtinGaloisEqPred1652 : Prop := Arithmetic2.AbelianHeightsNs460.IsLogHeightFinrankNcardExistsPred → IsFinrankExistsPred32

def IsFinrankExistsPred60 : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x y : F, x ^ n + y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def IsArtinGaloisEqPred648 : Prop := IsAbelianHeightsExistsPred262 1 → IsFinrankExistsPred60

def IsFinrankExistsPred38 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, a ≠ 0 → b ≠ 0 → ∀ n : ℕ, C * (1 + ht a + ht b) ≤ n →
      a * x ^ n + b * y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def IsArtinGaloisEqPred1194 : Prop := IsAbelianHeightsExistsPred262 1 → IsFinrankExistsPred38

def PrimeSpectrumValSumStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Finset F) (x : F), (∀ z ∈ s, z ≠ 0) → x ≠ 0 →
    x ≠ 1 → (∀ v : HeightOneSpectrum (𝓞 F), (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) →
      ∃ z ∈ s, v.valuation F z ≠ 1) →
    logarithmicRadical x ≤ 2 * ∑ z ∈ s, ht z

def IsFinrankExistsPred120 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, IntermediateField.adjoin ℚ {a, b, x, y} = ⊤ → a ≠ 0 → b ≠ 0 → ∀ n : ℕ,
      C * (1 + ht a + ht b) ≤ n → a * x ^ n + b * y ^ n = 1 →
        x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def IsArtinGaloisEqPred854 : Prop :=
  PrimeSpectrumValSumStruct2 → Arithmetic2.AbelianHeightsNs460.CombinatoricsGraphNs18 → IsFinrankExistsPred32 → IsAbelianHeightsExistsPred262 1 → IsFinrankExistsPred120

def ArtinGaloisStruct132 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] (z : K),
    ht (algebraMap K F z) = ht z

def IsArtinGaloisEqPred1850 : Prop := ArtinGaloisStruct132 → IsFinrankExistsPred120 → IsFinrankExistsPred38

def IsArtinGaloisEqPred1810 : Prop := IsFinrankExistsPred120 → IsFinrankExistsPred60

end Corollaries
