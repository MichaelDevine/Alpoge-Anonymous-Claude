import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup

namespace AuxNs1944.AuxNs5077

open NumberField Module IntermediateField

noncomputable def aux_sym_1506 (k : AuxStruct297) : AuxNs181 k →* (aux_sym_4014 ≃ₐ[ℚ] aux_sym_4014) where
  toFun g := { g.1 with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem aux_injective_lem_268 (k : AuxStruct297) : Function.Injective (aux_sym_1506 k) := fun _ _ h =>
  Subtype.ext (RingEquiv.ext fun z => DFunLike.congr_fun h z)

theorem galois_eq_lem_2 (k : AuxStruct297) : (aux_sym_1506 k).range = k.fixingSubgroup := by
  ext f
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun ⟨g, hg⟩ x hx => hg ▸ g.2 x hx, fun h => ⟨⟨f.toRingEquiv, h⟩, rfl⟩⟩

theorem galois_eq_of_number_field_subgroup_lem_2 {k : AuxStruct297} [NumberField k] {N : Subgroup (AuxNs181 k)} (hN : subgroupFinsetDef_9 N) :
    (fixedField (N.map (aux_sym_1506 k))).fixingSubgroup = N.map (aux_sym_1506 k) := by
  have : IsAlgClosure ℚ aux_sym_4014 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ aux_sym_4014 := IsAlgClosure.isGalois ℚ aux_sym_4014
  obtain ⟨S, hS⟩ := hN
  have : FiniteDimensional ℚ (adjoin ℚ (S : Set aux_sym_4014)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h1 : (k ⊔ adjoin ℚ (S : Set aux_sym_4014)).fixingSubgroup ≤ N.map (aux_sym_1506 k) := by
    intro f hf
    rw [IntermediateField.mem_fixingSubgroup_iff] at hf
    exact ⟨⟨f.toRingEquiv, fun x hx => hf x (le_sup_left (a := k) hx)⟩,
      hS _ fun z hz => hf z (le_sup_right (a := k) (subset_adjoin ℚ _ hz)), rfl⟩
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨N.map (aux_sym_1506 k), Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono h1 (IntermediateField.fixingSubgroup_isOpen _))⟩

end AuxNs1944.AuxNs5077
