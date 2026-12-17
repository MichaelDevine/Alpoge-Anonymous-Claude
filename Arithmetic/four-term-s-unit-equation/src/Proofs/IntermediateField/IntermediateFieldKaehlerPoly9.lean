module
public import Proofs.Kaehler.KaehlerPolySubmodule
public import Mathlib.RingTheory.DedekindDomain.Different

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial IntermediateField

def AuxNs5580 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ O : ValuationSubring K, algHomDef_96 k K O →
    (∃ x : K, x ∉ O) → ∃ π : K, auxDef_7 K O π

def AuxNs3611 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), algHomDef_96 k K O →
    auxDef_7 K O π → ∀ u ∈ O, auxDef_3016 k K π u ∈ O

def AuxNs6054 : Prop := AuxNs3611 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), algHomDef_96 k K O →
    auxDef_7 K O π → ∀ s : K,
      kaehlerSubmoduleDef_2 k K O (s • KaehlerDifferential.D k K t) ↔ s / auxDef_3016 k K t π ∈ O

def aux_sym_7555 : Prop := AuxNs3611 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (t : K) (P : k[X]) (O : ValuationSubring K) (π : K), Transcendental k t → FiniteDimensional k⟮t⟯ K →
    Irreducible P → aux_decl_277 k K t P O → auxDef_7 K O π →
      auxDef_3016 k K t π * aeval t P / π ∈ O ∧ π / (auxDef_3016 k K t π * aeval t P) ∈ O

def idealAlgHomDef_8 : Prop := ∀ (A B : Type) [CommRing A] [IsDomain A] [IsDedekindDomain A] [CommRing B] [IsDomain B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [Algebra ℚ A] (p : Ideal A)
  [p.IsMaximal] (P : Ideal B) [P.IsPrime] (e : ℕ), p ≠ ⊥ → 0 < e → P ^ e ∣ p.map (algebraMap A B) →
    ¬ P ^ (e + 1) ∣ p.map (algebraMap A B) → ¬ P ^ e ∣ differentIdeal A B

def AuxNs2927 : Prop := idealAlgHomDef_8 → AuxNs5580 → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K] (t : K) (P : k[X]), Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ x ∈ polyDef_201 k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b) ↔
      ∀ O : ValuationSubring K, aux_decl_277 k K t P O → ∀ π : K, auxDef_7 K O π → s * aeval t P / π ∈ O

def kaehlerPolyTraceDef : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (P : k[X]),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ O : ValuationSubring K, aux_decl_277 k K t P O → kaehlerSubmoduleDef_2 k K O (s • KaehlerDifferential.D k K t)) ↔
      ∀ x ∈ polyDef_201 k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b

def AuxNs5541 : Prop := AuxNs5580 → AuxNs3611 → AuxNs6054 → aux_sym_7555 →
  idealAlgHomDef_8 → AuxNs2927 → kaehlerPolyTraceDef

end aux_sym_5167.aux_sym_9420
