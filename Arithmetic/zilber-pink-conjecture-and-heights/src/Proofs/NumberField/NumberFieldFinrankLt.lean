import Proofs.NumberField.NumberFieldPlaceFinrank5

namespace aux_sym_5167.aux_sym_10058
open NumberField Module NumberField.mixedEmbedding

private lemma aux_lt_lem_762 (F : Type) [Field F] [NumberField F] : 0 < finrankExpDef F := by
  unfold finrankExpDef
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

theorem aux_lem_30585 : numberFieldPlaceProdDef_3 := by
  intro F _ _ I N hI hN hnorm
  set μ := finrankExpDef F
  have hμ : 0 < μ := aux_lt_lem_762 F
  obtain ⟨u, hu, h_step_18966⟩ := aux_lem_26868 F I N hI hN hnorm
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
  refine ⟨u, hu, fun w => ?_⟩
  have hx : normAtPlace w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w)) = 2 * μ * N w :=
    normAtPlace_mixedSpaceOfRealSpace (by have := hN w; positivity)
  have hu' : normAtPlace w (mixedEmbedding F u) = w u := normAtPlace_apply w u
  have h1 := normAtPlace_add_le w
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u) (mixedEmbedding F u)
  have h2 := normAtPlace_add_le w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
    (-(mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u))
  rw [sub_add_cancel, hx, hu'] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hx, normAtPlace_neg, hu'] at h2
  have := h_step_18966 w
  constructor <;> linarith

end aux_sym_5167.aux_sym_10058
