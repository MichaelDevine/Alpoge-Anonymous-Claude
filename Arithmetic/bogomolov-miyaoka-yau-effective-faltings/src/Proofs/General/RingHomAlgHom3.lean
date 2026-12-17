import Proofs.General.AuxLemmas639

namespace aux_sym_5167.AuxNs5216.AuxNs3226

theorem of_ring_hom_lem_190 {L K ι : Type} [Field L] [CharZero L] [Field K] [CharZero K] (φ : L →+* K)
    (x : ι → L) (hx : IsTranscendenceBasis ℚ x) :
    IsTranscendenceBasis ℚ (fun i => (⟨φ (x i), ⟨x i, rfl⟩⟩ : φ.toRatAlgHom.fieldRange)) :=
  (AlgEquiv.ofInjectiveField φ.toRatAlgHom).isTranscendenceBasis hx

end aux_sym_5167.AuxNs5216.AuxNs3226
