module
public import Proofs.CombinatoricsGraph.ArtinGaloisNs1944DiscrInjNat

@[expose] public section

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1944

open Polynomial Real Module NumberField IsDedekindDomain AbcStatement

def PrimeSpectrumDiscrValStruct4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p : ℤ[X]) (n : ℕ) (α : Fin n → L)
    (v : HeightOneSpectrum (𝓞 L)) (i j k l : Fin n), p ≠ 0 → IsProdEqPred16 p α →
    v.valuation L (p.discr : L) = 1 → i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      v.valuation L (abelianHeightsDef_500 (α i) (α j) (α k) (α l)) = 1 ∧
        v.valuation L (abelianHeightsDef_500 (α i) (α j) (α k) (α l) - 1) = 1

def PrimeSpectrumValAbsStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (D : ℤ) (x : L), D ≠ 0 →
    (∀ v : HeightOneSpectrum (𝓞 L), v.valuation L (D : L) = 1 →
      v.valuation L x = 1 ∧ v.valuation L (x - 1) = 1) →
    logarithmicRadical x ≤ log |(D : ℝ)|

def WittSubspaceNs362 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (σ : L →+* ℂ) (x : L),
    log ‖σ x‖ ≤ finrank ℚ L * ht x

def IsFinrankNatDegExistsPred2 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ), p.natDegree = n → 1 ≤ n →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (α : Fin n → L) (σ : L →+* ℂ),
      IsProdEqPred16 p α ∧ IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ finrank ℚ L ≤ n.factorial ∧
        IsProdEqPred16 p fun i => σ (α i)

def IsArtinGaloisLePred94 : Prop := ∀ (d : ℕ) (ε A A' : ℝ), ArtinGaloisNs1958 d ε A → A ≤ A' → ArtinGaloisNs1958 d ε A'

def IsAbelianHeightsExistsPred56 : Prop :=
  ∀ (n : ℕ) (A : ℝ), 3 ≤ n → 0 ≤ A → (∀ d, 1 ≤ d → d ≤ n.factorial → ArtinGaloisNs1958 d 1 A) → IsDiscrFinrankAbsNeZeroPred6 →
    ∀ p : ℤ[X], p.natDegree = n → p.discr ≠ 0 →
      ∃ α : Fin n → ℂ, IsProdEqPred16 p α ∧
        ∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          ‖abelianHeightsDef_500 (α i) (α j) (α k) (α l)‖ ≤
            exp (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)) *
              log |(p.discr : ℝ)| + n.factorial * A)

def IsArtinGaloisEqPred128 : Prop :=
  IsFinrankNatDegExistsPred2 → DiscrInjNatDegStruct → PrimeSpectrumDiscrValStruct4 → PrimeSpectrumValAbsStruct → WittSubspaceNs362 →
    IsAbelianHeightsExistsPred56

def IsAbsNeZeroPred64 : Prop :=
  ∀ (n : ℕ) (A : ℝ) (D : ℤ), 3 ≤ n → 0 ≤ A → D ≠ 0 →
    absDef_96 n (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)) *
      log |(D : ℝ)| + n.factorial * A) D ≤ artinGaloisDef_138 n A * |(D : ℝ)| ^ artinGaloisDef_418 n A

def IsArtinGaloisLePred136 : Prop :=
  ∀ (n : ℕ) (A : ℝ), 3 ≤ n → 0 ≤ A → (∀ d, 1 ≤ d → d ≤ n.factorial → ArtinGaloisNs1958 d 1 A) → IsDiscrFinrankAbsNeZeroPred6 →
    IsDiscrNatDegAbsExistsPred n (artinGaloisDef_138 n A) (artinGaloisDef_418 n A)

def IsArtinGaloisEqPred1898 : Prop := IsDiscrNatDegNormExistsPred2 → IsAbelianHeightsExistsPred56 → IsAbsNeZeroPred64 → IsArtinGaloisLePred136

def IsArtinGaloisEqPred1586 : Prop := IsDiscrNatDegAbsExistsPred 2 1 1

def IsArtinGaloisLePred24 : Prop :=
  ∀ (n : ℕ) (C e C' e' : ℝ), IsDiscrNatDegAbsExistsPred n C e → 0 ≤ C → C ≤ C' → e ≤ e' → IsDiscrNatDegAbsExistsPred n C' e'

def IsArtinGaloisEqPred2210 : Prop :=
  IsArtinGaloisEqPred1586 → IsArtinGaloisLePred94 → IsArtinGaloisLePred136 → Uniform2 → IsDiscrFinrankAbsNeZeroPred6 → IsArtinGaloisExistsPred74

def IsArtinGaloisEqPred1664 : Prop :=
  IsArtinGaloisEqPred1586 → IsArtinGaloisLePred94 → IsArtinGaloisLePred24 → IsArtinGaloisLePred136 → IsComputableExistsPred148 → IsDiscrFinrankAbsNeZeroPred6 →
    IsComputableExistsPred206

end Arithmetic2.ArtinGaloisNs1944
