import Proofs.MatrixLinear.AllDegreesFormInfPlaceNormPart2

namespace Arithmetic2.AllDegreesForm
open NumberField Module NumberField.mixedEmbedding

private lemma finrank_lt_lem_68 (F : Type) [Field F] [NumberField F] : 0 < finrankExpDef_4 F := by
  unfold finrankExpDef_4
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

theorem core_arithmetic_eq_lem_23668 : InfPlaceIdealNormIdealStruct18 := by
  intro F _ _ I N hI hN hnorm
  set μ := finrankExpDef_4 F
  have hμ : 0 < μ := finrank_lt_lem_68 F
  obtain ⟨u, hu, h_eq_hyp_3334⟩ := matrix_linear_eq_lem_11342 F I N hI hN hnorm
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
  have := h_eq_hyp_3334 w
  constructor <;> linarith

end Arithmetic2.AllDegreesForm
