import Proofs.Convex.ConvexMatrixDet2
import Proofs.Matrix.MatrixDetLinIndepMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology Set

theorem aux_lem_18575 (h4 : auxDef_11251) (h_step_21241 : auxDef_12317) (h_step_256 : auxDef_2417) : complexEventuallyNhdsDef_8 := by
  intro g r κ _ D β 𝒳 hD h_step_3241 hβ hc hX h_step_14397 h_step_41252
  obtain ⟨w, hw, hg⟩ := h_step_41252
  have hm : ∀ u ∈ D, β u ∈ aux_sym_10858 g r := fun u hu => h_step_14397 ⟨u, hu, rfl⟩
  have aux_sym_446 : ∀ X ∈ 𝒳, ∀ y ∈ aux_sym_10858 g r, y ∈ closure X → y ∈ X := by
    intro X hXm y hy hyc
    obtain ⟨𝔩, T, hN, rfl⟩ := hX X hXm
    exact (h_step_256 g r 𝔩 T hN).2.2.1 y hy hyc
  have h_step_13386 : ∀ x ∈ D, ContinuousAt β x := fun x hx =>
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hβ i j x hx).continuousAt
  have h_step_54648 : ContinuousOn β D := fun x hx => (h_step_13386 x hx).continuousWithinAt
  obtain ⟨X, hXm, V, hVo, hVn, h_step_23407, h_step_39105⟩ := MatrixDetNs25.complex_mem_of_eventually_nhds_lem hD h_step_54648 hm hc aux_sym_446 hw hg
  refine ⟨X, hXm, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨𝔩, T, hN, rfl⟩ := hX X hXm
  refine MatrixDetNs25.mem_of_complex_eventually_lem hD h_step_3241.isPreconnected hVo hVn h_step_23407 h_step_39105 ?_ u hu
  intro w' hw' hacc
  have hbw : β w' ∈ aux_sym_179 𝔩 T := by
    refine aux_sym_446 _ hXm (β w') (hm w' hw') ?_
    have k := mem_closure_image (h_step_13386 w' hw') hacc
    refine closure_mono ?_ k
    rintro _ ⟨u', hu', rfl⟩
    exact hu'.self_of_nhds
  obtain ⟨-, h_step_4897, -⟩ := h_step_256 g r 𝔩 T hN
  obtain ⟨hN', hws, -⟩ := h_step_4897 (β w') hbw
  obtain ⟨D', Φ, Ξ, hC⟩ := h_step_21241 g r 𝔩 (β w') hN'
  have h_step_5657 : aux_sym_179 𝔩 T = Φ '' D' := by rw [← hws, hC.op.2.2.2.2]
  rw [h_step_5657] at hacc ⊢
  have aux_sym_6395 : (aux_sym_7649 (β w')).det ≠ 0 := (h4 g r (β w') (hm w' hw')).1
  exact MatrixDetNs25.eventually_nhds_mem_of_matrix_lem hD hβ (aux_sym_7649 (β w')) aux_sym_6395 hC.op.1 hC.op.2.2.1 Φ Ξ hC.ind
    (fun c hc => by
      obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := hC.rat c hc
      exact ⟨k, aux_sym_6640, aux_sym_969⟩) hw' hC.op.2.2.2.1 hacc

end aux_sym_2832
