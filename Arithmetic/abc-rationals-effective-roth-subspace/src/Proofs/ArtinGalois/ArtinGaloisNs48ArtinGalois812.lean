import Proofs.CoreArithmetic.CountingFieldsArtinGaloisNs2514Part2
import Mathlib.RingTheory.DedekindDomain.AdicValuation

section

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1054.ArtinGaloisNs48
open CountingFields NumberField Module IsDedekindDomain

open Classical in
def artinGaloisDef_812 (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (σ : L ≃ₐ[ℚ] L) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K →ₐ[ℚ] L)
      (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

def IsValPrimeSpectrumLtPred {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : 𝓞 L, w.valuation L (σ x - x) < 1

def IsPrimeSpectrumIdealValExistsPred2 {K : Type} [Field K] [NumberField K] (m l : ℕ) (z : K) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), (m : 𝓞 K) ∉ w.asIdeal → ∃ y : K, w.valuation K z =
      w.valuation K y ^ l

def MatrixLinearNs1614 : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m →
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → discr K ∣ (m : ℤ) ^ finrank ℚ K ^ 2

def ArtinGaloisNs1128 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ), Nonempty (K →ₐ[ℚ] L) → p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    (p : ℤ) ∣ discr K → ∃ σ, IsValPrimeSpectrumLtPred w σ ∧ artinGaloisDef_812 K σ ≠ 0

def ArtinGaloisNs2216 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (σ : L ≃ₐ[ℚ] L), p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    IsValPrimeSpectrumLtPred w σ → (p : ℤ) ^ artinGaloisDef_812 K σ ∣ discr K

def IsDiscrPrimeExistsPred : Prop := ∀ (K : Subfields) (p : ℕ), p.Prime → (p : ℤ) ∣ discr K.1 →
  ∃ σ, index K σ ≠ 0 ∧ (p : ℤ) ^ index K σ ∣ discr K.1

def ArtinGaloisNs1518 : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M]
  (m l p : ℕ) (z : K) (θ : M), z ≠ 0 → θ ^ l = algebraMap K M z →
    IntermediateField.adjoin K {θ} = ⊤ → IsPrimeSpectrumIdealValExistsPred2 m l z → p.Prime → (p : ℤ) ∣ discr M →
        p ∣ l * m ∨ (p : ℤ) ∣ discr K

def ArtinGaloisNs770 : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [Algebra K M]
    [FiniteDimensional K M]
  [Fintype ι] (l : ℕ) (θ : ι → M), 0 < l → (∀ i, θ i ≠ 0 ∧ θ i ^ l ∈ (algebraMap K M).range) →
    (∀ i j, θ i / θ j ∈ (algebraMap K M).range → i = j) → Fintype.card ι ≤ l ^ finrank K M

def ArtinGaloisNs152 : Prop := ArtinGaloisNs1128 → ArtinGaloisNs2216 → IsDiscrPrimeExistsPred

end ExplicitBounds.ArtinGaloisNs1054.ArtinGaloisNs48
