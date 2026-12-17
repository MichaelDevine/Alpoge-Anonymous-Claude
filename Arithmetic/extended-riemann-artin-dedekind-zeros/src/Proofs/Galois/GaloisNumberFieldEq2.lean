module

public import Proofs.Galois.GaloisNumberFieldPlace33

@[expose] public section

namespace aux_sym_10207.AuxNs135.AuxNs2701

open NumberField IsDedekindDomain
open scoped Pointwise

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem aux_eq_lem_2696 (c τ : Gal(M/ℚ)) (p : ℕ) :
    aux_sym_9833.idealAlgHomPrimeDef M (τ * c * τ⁻¹) p = aux_sym_9833.idealAlgHomPrimeDef M c p := by
  unfold aux_sym_9833.idealAlgHomPrimeDef
  split_ifs with h
  · congr 1
    refine congrArg Nat.cast (Nat.card_congr ?_)
    exact
      { toFun := fun P => ⟨τ⁻¹ • P.1,
          by obtain ⟨h1, h2⟩ := P.2.1; exact ⟨inferInstance, inferInstance⟩, by
            have hc := P.2.2.conj τ⁻¹
            have e : τ⁻¹ * (τ * c * τ⁻¹) * τ⁻¹⁻¹ = c := by group
            rw [e] at hc
            exact hc⟩
        invFun := fun P => ⟨τ • P.1,
          by obtain ⟨h1, h2⟩ := P.2.1; exact ⟨inferInstance, inferInstance⟩,
          P.2.2.conj τ⟩
        left_inv := fun P => Subtype.ext (smul_inv_smul τ P.1)
        right_inv := fun P => Subtype.ext (inv_smul_smul τ P.1) }
  · rfl

end aux_sym_10207.AuxNs135.AuxNs2701
