module
public import Proofs.SchemesCurves.CoreArithmeticNs3454LocalIff
public import Mathlib.RingTheory.DedekindDomain.Different

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial IntermediateField

def ArtinGaloisNs2542 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ O : ValuationSubring K, IsArtinGaloisMemPred28 k K O →
    (∃ x : K, x ∉ O) → ∃ π : K, IsValIffPred K O π

def ArtinGaloisNs1610 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), IsArtinGaloisMemPred28 k K O →
    IsValIffPred K O π → ∀ u ∈ O, mvpolyPolyDerivDef_20 k K π u ∈ O

def ArtinGaloisNs2790 : Prop := ArtinGaloisNs1610 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), IsArtinGaloisMemPred28 k K O →
    IsValIffPred K O π → ∀ s : K,
      IsSubmoduleAbsExistsPred64 k K O (s • KaehlerDifferential.D k K t) ↔ s / mvpolyPolyDerivDef_20 k K t π ∈ O

def ArtinGaloisNs2198 : Prop := ArtinGaloisNs1610 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (t : K) (P : k[X]) (O : ValuationSubring K) (π : K), Transcendental k t → FiniteDimensional k⟮t⟯ K →
    Irreducible P → IsPolynomialRingsEqPred4 k K t P O → IsValIffPred K O π →
      mvpolyPolyDerivDef_20 k K t π * aeval t P / π ∈ O ∧ π / (mvpolyPolyDerivDef_20 k K t π * aeval t P) ∈ O

def IdealPrimeStruct44 : Prop := ∀ (A B : Type) [CommRing A] [IsDomain A] [IsDedekindDomain A] [CommRing B] [IsDomain B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [Algebra ℚ A] (p : Ideal A)
  [p.IsMaximal] (P : Ideal B) [P.IsPrime] (e : ℕ), p ≠ ⊥ → 0 < e → P ^ e ∣ p.map (algebraMap A B) →
    ¬ P ^ (e + 1) ∣ p.map (algebraMap A B) → ¬ P ^ e ∣ differentIdeal A B

def PolynomialRingsDedekindNs : Prop := IdealPrimeStruct44 → ArtinGaloisNs2542 → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K] (t : K) (P : k[X]), Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ x ∈ IsAbsMemPred52 k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b) ↔
      ∀ O : ValuationSubring K, IsPolynomialRingsEqPred4 k K t P O → ∀ π : K, IsValIffPred K O π → s * aeval t P / π ∈ O

def IrredStruct6 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (P : k[X]),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ O : ValuationSubring K, IsPolynomialRingsEqPred4 k K t P O → IsSubmoduleAbsExistsPred64 k K O (s • KaehlerDifferential.D k K t)) ↔
      ∀ x ∈ IsAbsMemPred52 k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b

def PolynomialRingsNs1860 : Prop := ArtinGaloisNs2542 → ArtinGaloisNs1610 → ArtinGaloisNs2790 → ArtinGaloisNs2198 →
  IdealPrimeStruct44 → PolynomialRingsDedekindNs → IrredStruct6

end Arithmetic2.CoreArithmeticNs3454
