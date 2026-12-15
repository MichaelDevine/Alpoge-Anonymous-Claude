import Proofs.WittSubspace.AllDegreesFormLinIndepEq

noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem finrank_card_le_of_prime_lem (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittSubspaceNs46 P)) : s.card ≤ finrank ℚ 𝔽 := by
  have e : (𝓞 𝔽 →+* WittSubspaceNs46 P) ≃ (𝓞 𝔽 →ₐ[ℤ] WittSubspaceNs46 P) := RingHom.equivIntAlgHom _ _
  have : Finite (𝓞 𝔽 →+* WittSubspaceNs46 P) := Finite.of_equiv _ e.symm
  calc s.card ≤ Nat.card (𝓞 𝔽 →+* WittSubspaceNs46 P) :=
        (Nat.card_eq_finsetCard s).symm.trans_le (Finite.card_subtype_le _)
    _ = Nat.card (𝓞 𝔽 →ₐ[ℤ] WittSubspaceNs46 P) := Nat.card_congr e
    _ ≤ finrank ℤ (𝓞 𝔽) := card_algHom_le_finrank ℤ (𝓞 𝔽) (WittSubspaceNs46 P)
    _ = finrank ℚ 𝔽 := RingOfIntegers.rank 𝔽

end Arithmetic2.AllDegreesForm
