import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearNs2262
import Proofs.MatrixLinear.MatrixLinearNs1230MatrixLinearMem

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology Set

theorem core_arithmetic_eq_lem_14322 (h4 : IsDetIffPred6) (h_dvd_hyp_98 : IsMatrixLinearExistsPred552) (h_eq_hyp_32 : IsMatrixLinearIffPred28) : AnalyticStruct := by
  intro g r κ _ D β 𝒳 hD h_step_hyp_3686 hβ hc hX h_step_hyp_16344 h_step_hyp_46676
  obtain ⟨w, hw, hg⟩ := h_step_hyp_46676
  have hm : ∀ u ∈ D, β u ∈ absDef_574 g r := fun u hu => h_step_hyp_16344 ⟨u, hu, rfl⟩
  have polynomial_rings_eq_lem_148 : ∀ X ∈ 𝒳, ∀ y ∈ absDef_574 g r, y ∈ closure X → y ∈ X := by
    intro X hXm y hy hyc
    obtain ⟨𝔩, T, hN, rfl⟩ := hX X hXm
    exact (h_eq_hyp_32 g r 𝔩 T hN).2.2.1 y hy hyc
  have h_cont_mem_hyp_2 : ∀ x ∈ D, ContinuousAt β x := fun x hx =>
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hβ i j x hx).continuousAt
  have h_step_hyp_61750 : ContinuousOn β D := fun x hx => (h_cont_mem_hyp_2 x hx).continuousWithinAt
  obtain ⟨X, hXm, V, hVo, hVn, h_step_hyp_26468, h_le_hyp_10942⟩ := MatrixLinearNs1230.matrix_linear_mem_of_cont_lem hD h_step_hyp_61750 hm hc polynomial_rings_eq_lem_148 hw hg
  refine ⟨X, hXm, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨𝔩, T, hN, rfl⟩ := hX X hXm
  refine MatrixLinearNs1230.matrix_linear_mem_of_abs_lem hD h_step_hyp_3686.isPreconnected hVo hVn h_step_hyp_26468 h_le_hyp_10942 ?_ u hu
  intro w' hw' hacc
  have hbw : β w' ∈ submoduleAbsDef 𝔩 T := by
    refine polynomial_rings_eq_lem_148 _ hXm (β w') (hm w' hw') ?_
    have k := mem_closure_image (h_cont_mem_hyp_2 w' hw') hacc
    refine closure_mono ?_ k
    rintro _ ⟨u', hu', rfl⟩
    exact hu'.self_of_nhds
  obtain ⟨-, h_step_hyp_5586, -⟩ := h_eq_hyp_32 g r 𝔩 T hN
  obtain ⟨hN', hws, -⟩ := h_step_hyp_5586 (β w') hbw
  obtain ⟨D', Φ, Ξ, hC⟩ := h_dvd_hyp_98 g r 𝔩 (β w') hN'
  have h_step_hyp_6472 : submoduleAbsDef 𝔩 T = Φ '' D' := by rw [← hws, hC.op.2.2.2.2]
  rw [h_step_hyp_6472] at hacc ⊢
  have diff_det_eq_of_matrix_lem_6 : (matrixLinearDef_1116 (β w')).det ≠ 0 := (h4 g r (β w') (hm w' hw')).1
  exact MatrixLinearNs1230.matrix_linear_prop_of_analytic_lin_indep_lem_2 hD hβ (matrixLinearDef_1116 (β w')) diff_det_eq_of_matrix_lem_6 hC.op.1 hC.op.2.2.1 Φ Ξ hC.ind
    (fun c hc => by
      obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := hC.rat c hc
      exact ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩) hw' hC.op.2.2.2.1 hacc

end OptimalSubvarieties
