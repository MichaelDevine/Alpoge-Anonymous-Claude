module
public import Mathlib

@[expose] public section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs28

def IsCoreArithmeticEqPred1484 : Prop :=
  ∀ (k S K L : Type) [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L)

def IsCoreArithmeticEqPred580 : Prop :=
  ∀ (k S K L : Type) [Field k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L) →
      IsNoetherianRing (integralClosure S L) ∧ IsIntegrallyClosed (integralClosure S L) ∧
        IsFractionRing (integralClosure S L) L

def IsCoreArithmeticEqPred1398 : Prop :=
  ∀ (k S K L : Type) [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L) ∧ IsNoetherianRing (integralClosure S L) ∧
      IsIntegrallyClosed (integralClosure S L) ∧ IsFractionRing (integralClosure S L) L

end Arithmetic2.AbelianHeights.PolynomialRingsNs28
