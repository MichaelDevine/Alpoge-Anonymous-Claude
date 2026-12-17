import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

theorem aux_lem_15179 : auxDef_4897 := by
  intro hX k F _ _ _ hF L hL
  obtain ⟨x, hxL, h_step_10163⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hL)
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c hc =>
    h_step_10163 (IntermediateField.mem_bot.mpr ⟨c, hc.symm⟩)
  obtain ⟨aux_sym_6778, hfin⟩ := hX k F x hxc
  set x' : L := ⟨x, hxL⟩
  set M : IntermediateField k L := IntermediateField.adjoin k {x'}
  let _ : Algebra M F := ((algebraMap L F).comp (algebraMap M L)).toAlgebra
  have _ : IsScalarTower M L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have aux_sym_5060 : M.map L.val = IntermediateField.adjoin k {x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let e : IntermediateField.adjoin k {x} ≃+* M :=
    ((M.equivMap L.val).trans (IntermediateField.equivOfEq aux_sym_5060)).symm.toRingEquiv
  have _ : FiniteDimensional M F :=
    Module.Finite.of_equiv_equiv e (RingEquiv.refl F) (by
      ext y
      obtain ⟨w, rfl⟩ := e.symm.surjective y
      have key : ((e.symm w : IntermediateField.adjoin k {x}) : F) = ((w : L) : F) := rfl
      simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.apply_symm_apply,
        RingEquiv.refl_apply]
      exact key.symm)
  have _ : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite M L F
  refine ⟨⟨hF.fld_78, hF.fld_2218, x', ?_, FiniteDimensional.left M L F⟩, inferInstance⟩
  exact (transcendental_algebraMap_iff (A := F) (algebraMap L F).injective).mp aux_sym_6778

end aux_sym_5167.AuxNs6291
