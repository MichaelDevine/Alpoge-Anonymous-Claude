module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7
public import Proofs.ArtinGalois.CorollariesDefsPrimeSpectrumIdeal
public import Proofs.TensorLiouville.CorollariesEuclidExists

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def WittSubspaceNs508 : Prop :=
  ∀ (f : ℤ[X]) (z : ℂ), f.Monic → aeval z f = 0 → (∀ w : ℂ, aeval w f = 0 → ‖w‖ ≤ ‖z‖) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (α : 𝓞 F), Algebra.adjoin ℚ {(α : F)} = ⊤ ∧
      finrank ℚ F ≤ f.natDegree ∧ aeval α f = 0 ∧ house (α : F) = ‖z‖

def DiscrFinrankAbsStruct12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F), Algebra.adjoin ℚ {(α : F)} = ⊤ →
    log |(discr F : ℝ)| ≤ (finrank ℚ F : ℝ) * ((finrank ℚ F : ℝ) - 1) * log (2 * max 1 (house (α : F)))

def FinrankStruct60 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), log (house x) / finrank ℚ F ≤ ht x

def AbelianHeightsStruct232 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : 𝓞 F), ht (y : F) ≤ log (max 1 (house (y : F)))

def CoeffNatDegAbsStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℤ[X]) (x : F),
    house (aeval x p) ≤ ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)| * house x ^ k

def IsCoeffNatDegNormEqZeroPred2 : Prop :=
  ∀ (f : ℤ[X]) (R : ℝ), f.Monic → 0 ≤ R → (∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R) →
    ∀ k : ℕ, k ≤ f.natDegree → |(f.coeff k : ℝ)| ≤ (f.natDegree.choose k : ℝ) * R ^ (f.natDegree - k)

def PrimeSpectrumIdealDerivStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F) (f : ℤ[X]) (i : ℤ) (v : HeightOneSpectrum (𝓞 F)),
    aeval α f = 0 → f.eval i ≠ 0 → IsPrimeDvdPred22 (f.eval i) → v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
    ¬ v.asIdeal ∣ Ideal.span {aeval α (derivative f)} → v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}

def PolyPrimeSpectrumIdealStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F) (ψ : (𝓞 F)[X]) (f : ℤ[X]) (u r : ℕ) (i y : ℤ)
    (v : HeightOneSpectrum (𝓞 F)), f.map (Int.castRingHom (𝓞 F)) = (X - Polynomial.C α) ^ u * ψ → 1 ≤ u → u < r →
    f.eval i = y ^ r → f.eval i ≠ 0 → v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
    ¬ v.asIdeal ∣ Ideal.span {ψ.eval α} → v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}

def PrimeSpectrumIdealStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α β : 𝓞 F) (J : ℕ), β ≠ 0 → (∀ i : ℕ, i < J → α ≠ (i : 𝓞 F)) →
    (∀ i : ℕ, i < J → ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
      v.asIdeal ∣ Ideal.span {β} ∨ v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}) →
    IsPrimeSpectrumIdealNormIdealLtPred4 (prodDef_96 J) (α : F) ≤ J * (ht (α : F) + log (2 * J)) / 2 + ht (β : F)

def IsSeparableNatDegNormExistsPred : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ (J : ℕ) (R : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable →
    (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ IsPrimeDvdPred22 (f.eval (i : ℤ))) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R

def IsPolyNatDegNormExistsPred : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ (J : ℕ) (R : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (¬ ∃ c : ℤ, f = (X + Polynomial.C c) ^ r) →
    (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R

def IsSeparableCoeffNatDegExistsPred : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (∃ (J : ℕ) (B : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r → (f.map (Int.castRingHom ℚ)).Separable →
      (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ IsPrimeDvdPred22 (f.eval (i : ℤ))) → ∀ k : ℕ, |(f.coeff k : ℝ)| ≤ B) →
    ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r → (f.map (Int.castRingHom ℚ)).Separable →
      ¬ ∀ i : ℕ, i < M → IsPrimeDvdPred22 (f.eval (i : ℤ))

def IsPolyCoeffNatDegExistsPred2 : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (∃ (J : ℕ) (B : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r → (¬ ∃ c : ℤ, f = (X + Polynomial.C c) ^ r) →
      (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∀ k : ℕ, |(f.coeff k : ℝ)| ≤ B) →
    ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
      (∀ i : ℕ, i < M → ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + Polynomial.C c) ^ r

def IsAbelianHeightsEqPred38 : Prop :=
  IsSeparableExistsPred14 → WittSubspaceNs508 → DiscrFinrankAbsStruct12 → FinrankStruct60 → AbelianHeightsStruct232 → CoeffNatDegAbsStruct2 → IsCoeffNatDegNormEqZeroPred2 →
    PrimeSpectrumIdealDerivStruct → PrimeSpectrumIdealStruct → IsSeparableNatDegNormExistsPred

def IsAbelianHeightsEqPred218 : Prop :=
  IsSeparableExistsPred14 → WittSubspaceNs508 → DiscrFinrankAbsStruct12 → FinrankStruct60 → AbelianHeightsStruct232 → CoeffNatDegAbsStruct2 → IsCoeffNatDegNormEqZeroPred2 →
    PolyPrimeSpectrumIdealStruct → PrimeSpectrumIdealStruct → IsPolyNatDegNormExistsPred

def IsAbelianHeightsEqPred994 : Prop := IsSeparableNatDegNormExistsPred → IsCoeffNatDegNormEqZeroPred2 → IsSeparableCoeffNatDegExistsPred → IsSeparableNatDegExistsPred4

def IsAbelianHeightsEqPred1082 : Prop := IsPolyNatDegNormExistsPred → IsCoeffNatDegNormEqZeroPred2 → IsPolyCoeffNatDegExistsPred2 → IsNatDegExistsPred8

def IsAbelianHeightsEqPred146 : Prop := IsSeparableNatDegExistsPred4 → IsTensorLiouvilleExistsPred24

def IsMvpolyPolyExistsPred254 (S : Set ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0

def IsSqrtExistsPred (k : ℚ) (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * ((Real.sqrt k : ℝ) : ℂ) * Complex.I

def IsAbelianHeightsExistsPred156 : Prop :=
  ∀ S : Set ℂ, IsNormExistsPred32 S → 0 ∈ S → 1 ∈ S → (∃ z ∈ S, z.im ≠ 0) →
    ∃ k : ℚ, 0 < k ∧ IsSqrtExistsPred k S

def IsAbelianHeightsLtPred10 : Prop :=
  IsAbelianHeightsExistsPred156 →
    (∀ k : ℚ, 0 < k → ∀ S : Set ℂ, IsNormExistsPred32 S → 0 ∈ S → 1 ∈ S → IsSqrtExistsPred k S → IsMvpolyPolyExistsPred254 S) →
    ∀ S : Set ℂ, IsNormExistsPred32 S → IsMvpolyPolyExistsPred254 S

def IsSqrtExistsPred18 : Prop :=
  ∀ k : ℚ, 0 < k → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K ≃ₐ[ℚ] K) (τ : K →+* ℂ),
    (∀ x : K, τ (σ x) = starRingEnd ℂ (τ x)) ∧ (∀ x, σ x = x → ∃ q : ℚ, x = q) ∧
      ∀ a b : ℚ, ∃ x : K, τ x = (a : ℂ) + (b : ℂ) * ((Real.sqrt k : ℝ) : ℂ) * Complex.I

def ArtinGaloisNs1062 : Prop :=
  ∀ (K : Type) [Field K] (p : Fin 100 → K × K), ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ P.totalDegree ≤ 13 ∧
    ∀ j, MvPolynomial.eval ![(p j).1, (p j).2] P = 0

def AbsStruct60 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (B : ℝ), {x : K | ht x ≤ B}.Finite

def IsAbelianHeightsExistsPred26 {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (T : Set K) : Prop :=
  ∀ z ∈ T, ∀ w ∈ T, ∃ t : ℚ, (z - w) * σ (z - w) = (t : K) ^ 2

def MvpolyPolyInjStruct10 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (σ : K ≃ₐ[ℚ] K) (T : Set K) (p : Fin 100 → K)
    (P : MvPolynomial (Fin 2) K) (f : ℚ[X]) (A : Finset K),
    IsAbelianHeightsExistsPred26 σ T → (∀ j, p j ∈ T) → Function.Injective p → P ≠ 0 → P.totalDegree ≤ 13 →
    (∀ j, MvPolynomial.eval ![p j, σ (p j)] P = 0) →
    A = Finset.univ.image p ∪ Finset.univ.image (fun j => σ (p j)) →
    f.map (algebraMap ℚ K) = ∏ a ∈ A, (X - Polynomial.C a) →
    ∃ c₀ : ℝ, ∀ z ∈ T, z ∉ A → MvPolynomial.eval ![z, σ z] P ≠ 0 →
      IsPrimeSpectrumIdealNormIdealLtPred4 f z ≤ ((f.natDegree : ℝ) - 22) * ht z + c₀

def MvpolyPolyAbsStruct22 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (T : Set K), (∀ x, σ (σ x) = x) →
    (∀ x, σ x = x → ∃ q : ℚ, x = q) → IsAbelianHeightsExistsPred26 σ T →
    ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ {z ∈ T | MvPolynomial.eval ![z, σ z] P ≠ 0}.Finite

def IsAbelianHeightsEqPred764 : Prop := IsSeparableExistsPred4 → ArtinGaloisNs1062 → AbsStruct60 → MvpolyPolyInjStruct10 → MvpolyPolyAbsStruct22

def MvpolyPolyAbsStruct18 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (τ : K →+* ℂ) (S : Set ℂ),
    (∀ x : K, τ (σ x) = starRingEnd ℂ (τ x)) → S ⊆ Set.range τ →
    (∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ {z : K | τ z ∈ S ∧ MvPolynomial.eval ![z, σ z] P ≠ 0}.Finite) →
    IsMvpolyPolyExistsPred254 S

def IsAbelianHeightsEqPred1096 : Prop :=
  IsArtinGaloisEqPred52 → IsAbelianHeightsExistsPred156 → IsAbelianHeightsLtPred10 → IsSqrtExistsPred18 → MvpolyPolyAbsStruct22 → MvpolyPolyAbsStruct18 → IsMvpolyPolyEuclidExistsPred

end Corollaries
