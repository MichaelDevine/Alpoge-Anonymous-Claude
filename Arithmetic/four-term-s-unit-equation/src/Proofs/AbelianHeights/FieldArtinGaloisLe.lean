import Proofs.AbelianHeights.FieldFinPlaceLog

noncomputable section
namespace Arithmetic2.LevelSeven.Field
open NumberField IsDedekindDomain ArtinGaloisNs780

def IsArtinGaloisLePred26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (c : Fin 4 → F),
  S.Finite → {s : Fin 4 → F | IsPolynomialRingsPropPred2 s ∧ ∃ (x : Fin 4 → F) (n : Fin 4 → ℕ), (∃ i, n i ≠ 8) ∧
    (∀ i, 7 ≤ n i ∧ s i = c i * x i ^ n i / (c 0 * x 0 ^ n 0)) ∧
    ∀ v ∉ S, (Finset.univ.sup fun i => v.valuation F (x i)) = 1}.Finite
def PrimeSpectrumValAbsStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (i : Fin 4),
  S.Finite → {s : Fin 4 → F | s 0 = 1 ∧ IsPolynomialRingsPropPred2 s ∧ (IsPolynomialRingsEqPred1046 fun j => algebraMap F (AlgebraicClosure F) (s j)) ∧
    ∀ v ∉ S, v.valuation F (s i) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)}.Finite

def IsAbelianHeightsEqPred382 : Prop := ∀ A, IsSeparableCoeffNatDegLePred6 A → PrimeSpectrumValAbsStruct2
def IsMatrixLinearExistsPred340 : Prop := ∀ e C G G' A, WittSubspaceNs38 e C G G' A → PrimeSpectrumValAbsStruct2 → IsArtinGaloisLePred26

end Arithmetic2.LevelSeven.Field
