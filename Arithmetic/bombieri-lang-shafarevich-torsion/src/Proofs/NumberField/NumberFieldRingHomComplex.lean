import Proofs.General.AuxModule4
import Proofs.Scheme.SchemeNumberFieldAlgHom
import Proofs.MvPolynomial.MvpolyPolyRingHom37
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNonempty
import Proofs.MvPolynomial.MvpolyRingHomComplexEq3
import Proofs.NumberField.NumberFieldSubmoduleRingHomDefs
import Proofs.Scheme.SchemeNumberFieldPolyDefs

namespace AuxNs372

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain AuxNs1944
variable {K F : AuxStruct297}

def ringHomComplexDef_54 : Prop :=
  ∀ (K : AuxStruct297) (X : AuxNs4256 K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ aux_sym_3628 X σ), RingHomComplexDerivStruct t u →
    ∃ v : (Fin (dim X) → ℂ) →+ aux_sym_3628 X τ, RingHomComplexDerivStruct t v

end AuxNs372
