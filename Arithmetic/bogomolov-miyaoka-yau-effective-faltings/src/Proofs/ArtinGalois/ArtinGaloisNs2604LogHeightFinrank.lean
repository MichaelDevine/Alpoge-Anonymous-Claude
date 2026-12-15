import Proofs.AbelianHeights.AbelianSettingFinrankClosedExists

namespace AbelianSetting.ArtinGaloisNs2604
open NumberField Module Height

theorem log_height_finrank_exists_lem_4 {F : Ground} [NumberField F] (F' : IntermediateField F Algebraic2) [NumberField F']
    {ι : Type} (y : ι → F') :
    ∃ (F'' : Ground) (_ : NumberField F'') (y'' : ι → F''), F ≤ F'' ∧ (∀ l, (y'' l : Algebraic2) = y l) ∧
      finrank ℚ F'' = finrank ℚ F * finrank F F' ∧ logHeight y'' = logHeight y := by
  have : NumberField (F'.restrictScalars ℚ) := ‹NumberField F'›
  have : FiniteDimensional F F' := Module.Finite.of_restrictScalars_finite ℚ F F'
  refine ⟨F'.restrictScalars ℚ, inferInstance, fun l => ⟨y l, (y l).2⟩, fun x hx => ?_, fun _ => rfl,
    (Module.finrank_mul_finrank ℚ F F').symm, rfl⟩
  exact (IntermediateField.mem_restrictScalars ℚ).2 (F'.algebraMap_mem ⟨x, hx⟩)

end AbelianSetting.ArtinGaloisNs2604
