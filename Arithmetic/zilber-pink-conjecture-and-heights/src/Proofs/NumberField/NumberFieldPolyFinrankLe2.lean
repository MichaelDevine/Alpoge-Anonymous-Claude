import Proofs.NumberField.NumberFieldMatrixFinrank17

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem finrank_card_le_of_ring_hom_lem_3 (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* AuxNs265 P)) : s.card ≤ finrank ℚ 𝔽 := by
  have e : (𝓞 𝔽 →+* AuxNs265 P) ≃ (𝓞 𝔽 →ₐ[ℤ] AuxNs265 P) := RingHom.equivIntAlgHom _ _
  have : Finite (𝓞 𝔽 →+* AuxNs265 P) := Finite.of_equiv _ e.symm
  calc s.card ≤ Nat.card (𝓞 𝔽 →+* AuxNs265 P) :=
        (Nat.card_eq_finsetCard s).symm.trans_le (Finite.card_subtype_le _)
    _ = Nat.card (𝓞 𝔽 →ₐ[ℤ] AuxNs265 P) := Nat.card_congr e
    _ ≤ finrank ℤ (𝓞 𝔽) := card_algHom_le_finrank ℤ (𝓞 𝔽) (AuxNs265 P)
    _ = finrank ℚ 𝔽 := RingOfIntegers.rank 𝔽

end aux_sym_5167.aux_sym_10058
