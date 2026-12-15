module
public import Proofs.CoreArithmetic.CountingFieldsArtinGaloisNs2514
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

noncomputable section
namespace CountingFields.MatrixLinearNs510
open NumberField Module IsDedekindDomain

open Classical in
def artinGaloisDef_812 (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (σ : L ≃ₐ[ℚ] L) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K →ₐ[ℚ] L) (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

def IsValPrimeSpectrumLtPred {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : 𝓞 L, w.valuation L (σ x - x) < 1

def IsPrimeSpectrumIdealValExistsPred2 {K : Type} [Field K] [NumberField K] (m l : ℕ) (z : K) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), (m : 𝓞 K) ∉ w.asIdeal → ∃ y : K, w.valuation K z = w.valuation K y ^ l

def MatrixLinearNs1614 : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m →
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → discr K ∣ (m : ℤ) ^ finrank ℚ K ^ 2

def ArtinGaloisNs1128 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ), Nonempty (K →ₐ[ℚ] L) → p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    (p : ℤ) ∣ discr K → ∃ σ, IsValPrimeSpectrumLtPred w σ ∧ artinGaloisDef_812 K σ ≠ 0

def ArtinGaloisNs2216 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (σ : L ≃ₐ[ℚ] L), p.Prime → (p : 𝓞 L) ∈ w.asIdeal → IsValPrimeSpectrumLtPred w σ →
    (p : ℤ) ^ artinGaloisDef_812 K σ ∣ discr K

def IsDiscrPrimeExistsPred : Prop := ∀ (K : Subfields) (p : ℕ), p.Prime → (p : ℤ) ∣ discr K.1 →
  ∃ σ, index K σ ≠ 0 ∧ (p : ℤ) ^ index K σ ∣ discr K.1

def ArtinGaloisNs1518 : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  (m l p : ℕ) (z : K) (θ : M), z ≠ 0 → θ ^ l = algebraMap K M z → IntermediateField.adjoin K {θ} = ⊤ →
    IsPrimeSpectrumIdealValExistsPred2 m l z → p.Prime → (p : ℤ) ∣ discr M → p ∣ l * m ∨ (p : ℤ) ∣ discr K

def ArtinGaloisNs770 : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [Algebra K M] [FiniteDimensional K M]
  [Fintype ι] (l : ℕ) (θ : ι → M), 0 < l → (∀ i, θ i ≠ 0 ∧ θ i ^ l ∈ (algebraMap K M).range) →
    (∀ i j, θ i / θ j ∈ (algebraMap K M).range → i = j) → Fintype.card ι ≤ l ^ finrank K M

def ArtinGaloisNs2664 : Prop := ∀ d l : ℕ, 0 < l → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (K ι : Type) [Field K] [NumberField K]
  [Fintype ι] (m : ℕ) (z : ι → K), finrank ℚ K = d → 0 < m → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) →
    (∀ i, z i ≠ 0 ∧ IsPrimeSpectrumIdealValExistsPred2 m l (z i)) → (∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j) →
    (Fintype.card ι : ℝ) ≤ C * (m : ℝ) ^ ε

def PolynomialRingsNs2116 : Prop := MatrixLinearNs1614 → ArtinGaloisNs2514 → IsDiscrFinrankPrimeExistsPred2
def CoreArithmeticNs3778 : Prop := IsDiscrFinrankPrimeExistsPred2 → IsDiscrFinrankAbsExistsPred36 ∧ CoreArithmeticNs2078
def ArtinGaloisNs152 : Prop := ArtinGaloisNs1128 → ArtinGaloisNs2216 → IsDiscrPrimeExistsPred
def CoreArithmeticNs3700 : Prop := IsDiscrPrimeExistsPred → IsDiscrFinrankPrimeExistsPred2 → IsDiscrFinrankAbsExistsPred16
def ArtinGaloisNs166 : Prop := ArtinGaloisNs1518 → ArtinGaloisNs770 → IsDiscrFinrankPrimeExistsPred2 → ArtinGaloisNs2664
def AbelianHeightsNs56 : Prop := ArtinGaloisNs2664 → IsDiscrFinrankCardExistsPred4

theorem matrix_linear_prop_lem_2180 (core : ArtinGaloisNs2514) (dvd : MatrixLinearNs1614) (core_arithmetic_exists_lem_1016 : ArtinGaloisNs1128) (le : ArtinGaloisNs2216) (root : ArtinGaloisNs1518)
    (roots : ArtinGaloisNs770) (discr_log_prime_le_lem : PolynomialRingsNs2116) (multiplicity : CoreArithmeticNs3778) (index : ArtinGaloisNs152)
    (h_step_hyp_33782 : CoreArithmeticNs3700) (classes : ArtinGaloisNs166) (torsion : AbelianHeightsNs56) :
    IsDiscrFinrankPrimeExistsPred2 ∧ IsDiscrFinrankAbsExistsPred36 ∧ CoreArithmeticNs2078 ∧ IsDiscrFinrankAbsExistsPred16 ∧ IsDiscrFinrankCardExistsPred4 :=
  have h := discr_log_prime_le_lem dvd core
  ⟨h, (multiplicity h).1, (multiplicity h).2, h_step_hyp_33782 (index core_arithmetic_exists_lem_1016 le) h, torsion (classes root roots h)⟩

end CountingFields.MatrixLinearNs510
