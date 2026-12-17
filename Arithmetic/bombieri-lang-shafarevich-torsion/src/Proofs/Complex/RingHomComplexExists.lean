import Proofs.Computability.AlgHomPrimeComputableIff
import Proofs.Polynomial.PolyRingHomAlgHomLe
import Proofs.Polynomial.PolyRingHomPrimeIff
import Proofs.Norm.RingHomComplexNormExists
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq5

namespace aux_sym_9224

theorem ring_hom_complex_exists_lem_6 : ∃ (_ : Primcodable aux_sym_4014) (_ : aux_sym_7783.ComputableClass) (e : AuxNs2209) (ε : aux_sym_4014 →+* ℂ),
    aux_sym_7037 e ∧ AuxStruct232 ε := by
  obtain ⟨_, h⟩ := aux_exists_lem_554 aux_lem_20388
  obtain ⟨e, he⟩ := aux_lem_15662 aux_lem_20388 aux_lem_26308
  obtain ⟨ε, hε⟩ := aux_lem_17536
  exact ⟨_, h, e, ε, ⟨h.add, h.mul, aux_lem_26308, he⟩, hε⟩

end aux_sym_9224
