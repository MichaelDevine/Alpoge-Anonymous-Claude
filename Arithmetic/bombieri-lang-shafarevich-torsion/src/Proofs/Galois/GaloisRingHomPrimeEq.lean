import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom12
import Proofs.MvPolynomial.MvpolyPolyFinrank11
import Proofs.Galois.GaloisAlgHomPrime
import Proofs.Scheme.SchemeNumberFieldRingHom2

namespace AuxNs2092

open AuxNs1944
variable {p : ℕ} [Fact p.Prime]

theorem eq_of_ring_hom_lem_184 {Ω : Type} [Field Ω] [CharZero Ω] (e e' : aux_sym_4014 →+* Ω) :
    ∃ σ : RingAut aux_sym_4014, ∀ z, e (σ z) = e' z := by
  have : IsAlgClosure ℚ aux_sym_4014 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ aux_sym_4014 := IsAlgClosure.isGalois ℚ aux_sym_4014
  let _ : Algebra aux_sym_4014 Ω := e.toAlgebra
  have : IsScalarTower ℚ aux_sym_4014 Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨(e'.toRatAlgHom.restrictNormal' aux_sym_4014).toRingEquiv,
    fun z => e'.toRatAlgHom.restrictNormal_commutes aux_sym_4014 z⟩

end AuxNs2092
