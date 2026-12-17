import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup

namespace AuxNs1944.AuxNs4053

variable {p : ℕ} [Fact p.Prime]

instance h_step_34508 : IsAlgClosure ℚ aux_sym_4014 := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance h_step_54140 : IsGalois ℚ aux_sym_4014 := IsAlgClosure.isGalois ℚ aux_sym_4014

noncomputable def aux_sym_1506 : RingAut aux_sym_4014 →* (aux_sym_4014 ≃ₐ[ℚ] aux_sym_4014) where
  toFun g := { g with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem aux_lem_8555 (S : Finset aux_sym_4014) : ∃ (L : AuxStruct297) (_ : FiniteDimensional ℚ L)
    (r : RingAut aux_sym_4014 →* (L ≃ₐ[ℚ] L)), (∀ a ∈ S, a ∈ L) ∧ ∀ g (y : L), (r g y : aux_sym_4014) = g y := by
  let L := FiniteGaloisIntermediateField.adjoin ℚ (S : Set aux_sym_4014)
  have : Normal ℚ L.toIntermediateField := L.isGalois.to_normal
  exact ⟨L.toIntermediateField, inferInstance, (AlgEquiv.restrictNormalHom L).comp aux_sym_1506,
    fun a ha => FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set aux_sym_4014) ha,
    fun g y => AlgEquiv.restrictNormalHom_apply _ _ y⟩

theorem ne_zero_of_finset_lem_3 (S : Finset aux_sym_4014) (g : RingAut aux_sym_4014) :
    ∃ n ≠ 0, ∀ a ∈ S, (g ^ n) a = a := by
  obtain ⟨L, _, r, hS, hr⟩ := aux_lem_8555 S
  refine ⟨Nat.card (L ≃ₐ[ℚ] L), Nat.card_pos.ne', fun a ha => ?_⟩
  have := hr (g ^ Nat.card (L ≃ₐ[ℚ] L)) ⟨a, hS a ha⟩
  rw [map_pow, pow_card_eq_one'] at this
  exact this.symm

end AuxNs1944.AuxNs4053
