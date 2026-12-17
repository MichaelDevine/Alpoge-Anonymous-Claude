import Proofs.Measure.MeasurableMeasureIntegrable23
import Proofs.Measure.MeasurableMeasureIntegrableLe7

set_option autoImplicit false
namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_11820 : measurableMeasureIntegrableDef_2 := by
  intro n F F' Z _ _ _ _ _ _ _ ν _ φ K f hφ ⟨hK, hf, h0⟩
  have cf : HasCompactSupport f := .intro hK h0
  have := FiniteDimensional.complete ℝ F'
  exact ⟨fun m u hm m0 _ h => aux_sym_6929.aux_sym_105 hφ (g := fun y => ‖f y‖) (u := fun y => ‖u y‖) hf.continuous.norm cf.norm hm m0 (fun _ => norm_nonneg _) h,
    fun c ε hc hε => ⟨⟨hK.cthickening, aux_sym_6929.aux_lem_163 hφ hc hf cf, aux_sym_6929.aux_decl_429 h0 hε⟩, fun y => (aux_sym_6929.aux_sym_1508 hφ hc hf cf y).2⟩⟩

end aux_sym_7646.aux_sym_8701
