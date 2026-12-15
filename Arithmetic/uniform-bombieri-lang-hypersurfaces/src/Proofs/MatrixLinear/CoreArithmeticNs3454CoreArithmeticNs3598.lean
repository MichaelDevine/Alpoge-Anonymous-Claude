module
public import Proofs.MatrixLinear.CoreArithmeticNs3454ReducedAbsMemPred44
public import Proofs.MatrixLinear.CoreArithmeticNs3454MatrixDetCoeff

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial IntermediateField

def CoreArithmeticNs3598 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], ArtinGaloisStruct84 k K →
  ∀ x : K, (∀ O : ValuationSubring K, IsArtinGaloisMemPred28 k K O → x ∈ O) → x ∈ Set.range (algebraMap k K)

def CoreArithmeticNs4010 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (t x : K),
  x ∈ IsAbsMemPred44 k K t ↔ IsIntegral (Algebra.adjoin k ({t} : Set K)) x

def SchemesCurvesNs378 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], ArtinGaloisStruct84 k K →
  ∀ t : K, Transcendental k t → KaehlerDifferential.D k K t ≠ 0 ∧
    ∀ w : Ω[K⁄k], ∃ s : K, w = s • KaehlerDifferential.D k K t

def IsMatrixLinearExistsPred426 : Prop := SchemesCurvesNs378 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  ArtinGaloisStruct84 k K → 2 ≤ genus k K → ∃ (s₁ s₂ : Ω[K⁄k]) (t : K), IsArtinGaloisEqPred1176 k K s₁ ∧ IsArtinGaloisEqPred1176 k K s₂ ∧
    s₂ ≠ 0 ∧ s₁ = t • s₂ ∧ Transcendental k t

def ArtinGaloisNs108 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], ArtinGaloisStruct84 k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (e : Fin m → K), LinearIndependent k⟮t⟯ e ∧
    Submodule.span k⟮t⟯ (Set.range e) = ⊤ ∧ ∀ x : K, x ∈ IsAbsMemPred44 k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l

def ArtinGaloisNs1352 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], ArtinGaloisStruct84 k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (f : Fin m → K), LinearIndependent k⟮t⟯ f ∧
    Submodule.span k⟮t⟯ (Set.range f) = ⊤ ∧ ∀ x : K, x ∈ IsAbsMemPred42 k K t ↔ ∃ a b : Fin m → k[X],
      (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l

def MatrixLinearNs2162 : Prop := MatrixLinearNs114 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  ArtinGaloisStruct84 k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (e f : Fin m → K),
    LinearIndependent k⟮t⟯ e → Submodule.span k⟮t⟯ (Set.range e) = ⊤ →
    (∀ x : K, x ∈ IsAbsMemPred44 k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l) →
    LinearIndependent k⟮t⟯ f → Submodule.span k⟮t⟯ (Set.range f) = ⊤ →
    (∀ x : K, x ∈ IsAbsMemPred42 k K t ↔ ∃ a b : Fin m → k[X], (∀ l, b l ≠ 0) ∧
      (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l) →
    ∃ (ω : Fin m → K) (d : Fin m → ℤ), ArtinGaloisNs2306 k K t ω d

def MatrixLinearBasisNs2 : Prop := CoreArithmeticNs3598 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  ArtinGaloisStruct84 k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (ω : Fin m → K) (d : Fin m → ℤ),
    ArtinGaloisNs2306 k K t ω d → ∃ (ω' : Fin m → K) (d' : Fin m → ℤ) (l₀ : Fin m), MatrixLinearStruct256 k K t ω' d' l₀

end Arithmetic2.CoreArithmeticNs3454
