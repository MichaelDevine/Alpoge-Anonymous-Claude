import Proofs.NumberField.NumberFieldFinrankAlgHom4

namespace AuxNs4536.AuxNs5687
open NumberField Module Height

theorem number_field_finrank_le_of_intermediate_field_lem {F : aux_decl_563} [NumberField F] (F' : IntermediateField F aux_sym_335) [NumberField F']
    {ι : Type} (y : ι → F') :
    ∃ (F'' : aux_decl_563) (_ : NumberField F'') (y'' : ι → F''), F ≤ F'' ∧ (∀ l, (y'' l : aux_sym_335) = y l) ∧
      finrank ℚ F'' = finrank ℚ F * finrank F F' ∧ logHeight y'' = logHeight y := by
  have : NumberField (F'.restrictScalars ℚ) := ‹NumberField F'›
  have : FiniteDimensional F F' := Module.Finite.of_restrictScalars_finite ℚ F F'
  refine ⟨F'.restrictScalars ℚ, inferInstance, fun l => ⟨y l, (y l).2⟩, fun x hx => ?_, fun _ => rfl,
    (Module.finrank_mul_finrank ℚ F F').symm, rfl⟩
  exact (IntermediateField.mem_restrictScalars ℚ).2 (F'.algebraMap_mem ⟨x, hx⟩)

end AuxNs4536.AuxNs5687
