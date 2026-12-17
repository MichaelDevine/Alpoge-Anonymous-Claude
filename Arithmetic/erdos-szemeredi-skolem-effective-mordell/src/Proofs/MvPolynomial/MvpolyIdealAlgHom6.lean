module
public import Mathlib

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs109

def algHomDef_123 : Prop :=
  ∀ (S R : Type) [CommRing S] [CommRing R] [Algebra S R], Function.Injective (algebraMap S R) →
    Algebra.IsIntegral S R → ringKrullDim R = ringKrullDim S

def mvpolyIdealDef_25 : Prop :=
  ∀ (k : Type) [Field k] (d : ℕ) (h : MvPolynomial (Fin d) k), h ≠ 0 → ¬ IsUnit h →
    ringKrullDim (MvPolynomial (Fin d) k ⧸ Ideal.span {h}) + 1 = d

def idealDef_60 : Prop :=
  ∀ (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
    ∃ d : ℕ, ringKrullDim A = d ∧
      ∀ Q : Ideal A, Q.IsPrime → Q.height = 1 → ringKrullDim (A ⧸ Q) + 1 = d

def auxDef_5541 : Prop :=
  mvpolyIdealDef_25 → algHomDef_123 → idealDef_60

def idealAlgHomDef_7 : Prop :=
  ∀ (k S R : Type) [Field k] [CommRing S] [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [Algebra S R] [Algebra.IsIntegral S R] (I : Ideal S),
    Function.Injective (algebraMap S R) → I ≠ ⊥ → ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S →
    ∀ Q : Ideal R, Q.IsPrime → I.map (algebraMap S R) ≤ Q → 2 ≤ Q.height

def auxDef_12279 : Prop :=
  idealDef_60 → algHomDef_123 → idealAlgHomDef_7

end aux_sym_5167.aux_sym_6953.AuxNs109
