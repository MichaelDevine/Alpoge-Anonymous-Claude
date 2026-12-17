module
public import Proofs.IntermediateField.IntermediateFieldKaehlerPoly5
public import Proofs.MvPolynomial.MvpolyPolyPowerSeries5

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial IntermediateField

def AuxNs6158 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], IntermediateFieldAlgHomStruct k K →
  ∀ x : K, (∀ O : ValuationSubring K, algHomDef_96 k K O → x ∈ O) → x ∈ Set.range (algebraMap k K)

def AuxNs6890 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (t x : K),
  x ∈ auxDef_12189 k K t ↔ IsIntegral (Algebra.adjoin k ({t} : Set K)) x

def AuxNs2665 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IntermediateFieldAlgHomStruct k K →
  ∀ t : K, Transcendental k t → KaehlerDifferential.D k K t ≠ 0 ∧
    ∀ w : Ω[K⁄k], ∃ s : K, w = s • KaehlerDifferential.D k K t

def auxDef_9785 : Prop := AuxNs2665 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IntermediateFieldAlgHomStruct k K → 2 ≤ aux_sym_2928 k K → ∃ (s₁ s₂ : Ω[K⁄k]) (t : K), auxDef_7682 k K s₁ ∧ auxDef_7682 k K s₂ ∧
    s₂ ≠ 0 ∧ s₁ = t • s₂ ∧ Transcendental k t

def aux_sym_431 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IntermediateFieldAlgHomStruct k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (e : Fin m → K), LinearIndependent k⟮t⟯ e ∧
    Submodule.span k⟮t⟯ (Set.range e) = ⊤ ∧ ∀ x : K, x ∈ auxDef_12189 k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l

def AuxNs3074 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IntermediateFieldAlgHomStruct k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (f : Fin m → K), LinearIndependent k⟮t⟯ f ∧
    Submodule.span k⟮t⟯ (Set.range f) = ⊤ ∧ ∀ x : K, x ∈ auxDef_11221 k K t ↔ ∃ a b : Fin m → k[X],
      (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l

def AuxNs5270 : Prop := AuxNs357 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IntermediateFieldAlgHomStruct k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (e f : Fin m → K),
    LinearIndependent k⟮t⟯ e → Submodule.span k⟮t⟯ (Set.range e) = ⊤ →
    (∀ x : K, x ∈ auxDef_12189 k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l) →
    LinearIndependent k⟮t⟯ f → Submodule.span k⟮t⟯ (Set.range f) = ⊤ →
    (∀ x : K, x ∈ auxDef_11221 k K t ↔ ∃ a b : Fin m → k[X], (∀ l, b l ≠ 0) ∧
      (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l) →
    ∃ (ω : Fin m → K) (d : Fin m → ℤ), AuxStruct253 k K t ω d

def AuxNs5365 : Prop := AuxNs6158 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IntermediateFieldAlgHomStruct k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (ω : Fin m → K) (d : Fin m → ℤ),
    AuxStruct253 k K t ω d → ∃ (ω' : Fin m → K) (d' : Fin m → ℤ) (l₀ : Fin m), TraceStruct k K t ω' d' l₀

end aux_sym_5167.aux_sym_9420
