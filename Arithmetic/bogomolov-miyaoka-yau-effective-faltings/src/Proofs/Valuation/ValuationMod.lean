import Proofs.Galois.GaloisIntermediateFieldValuation6

namespace aux_sym_5167.AuxNs6291

theorem aux_decl_643 : auxDef_13394 := by
  intro _ _ hU L Ω _ _ _ t hb N b
  obtain ⟨hpos, ⟨w, h_step_35341, hw⟩, -⟩ := hU L Ω t hb N b
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hw
    simp [aux_sym_6360] at hw
    linarith
  refine ⟨w, hw0, fun b' hb' hs => ?_⟩
  rw [hs w h_step_35341, hb'] at hw
  simp [aux_sym_6360] at hw
  linarith

end aux_sym_5167.AuxNs6291
