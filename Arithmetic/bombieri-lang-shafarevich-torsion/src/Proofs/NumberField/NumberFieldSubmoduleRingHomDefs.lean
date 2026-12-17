import Proofs.Scheme.SchemeNumberFieldPolyDefs

namespace AuxNs372

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain AuxNs1944
variable {K F : AuxStruct297}

structure AuxStruct121 (X : AuxNs4256 K) where
  U : X.X.left.Opens
  t : Fin (dim X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (dim X) → ℂ) →+ aux_sym_3628 X σ, RingHomComplexDerivStruct t u

def auxDef_11832 : Prop := ∀ (K : AuxStruct297) (X : AuxNs4256 K), Nonempty (AuxStruct121 X)

def submoduleRingHomComplexDef_6 : Prop :=
  ∀ (K : AuxStruct297) (X : AuxNs4256 K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ aux_sym_3628 X σ), RingHomComplexDerivStruct t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (dim X) → ℂ)) = ⊤

def ringHomCardDef : Prop :=
  ∀ (K : AuxStruct297) (X : AuxNs4256 K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ), n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := aux_sym_3628 X i) n).ker = n ^ (2 * dim X)

end AuxNs372
