module
public import Proofs.MatrixLinear.SharpFormMatrixLinearPred110

namespace Arithmetic2.V.SharpForm

public theorem core_arithmetic_eq_lem_8412 : IsMatrixLinearEqPred1390 := by
  intro hS IsConvexMeasureExistsPred82 hP F _ _ 𝒢 a a' X L r ι γ β _ _ _ ξ y I v u h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 h12
  have hs : 𝒢.IsMatrixLinearPropPred110 a a' X L r ξ y I v u := ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100, h_step_hyp_13094, h12⟩
  obtain ⟨N, τ, hb, hu, hl, h_exists_hyp_278⟩ := hS F 𝒢 a a' X L r ι γ β ξ y I v u hs
  refine ⟨N, τ, hb, hu, hl, fun w C => ?_⟩
  have hz := IsConvexMeasureExistsPred82 F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl h_exists_hyp_278 w C
  have hp := hP F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl h_exists_hyp_278 w C
  exact ⟨hz.1, fun q hq hn hw hwq => ⟨hz.2 q hq hn hw hwq, hp q hq hn hw hwq⟩⟩

end Arithmetic2.V.SharpForm
