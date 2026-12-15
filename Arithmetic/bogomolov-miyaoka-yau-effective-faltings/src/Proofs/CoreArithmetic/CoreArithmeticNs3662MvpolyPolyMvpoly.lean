import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8

namespace Arithmetic2.CoreArithmeticNs3662

theorem mvpolyPolyMvpolyDef_150 : IsArtinGaloisEqPred2124 := by
  intro _ _ hU L Ω _ _ _ t hb N b
  obtain ⟨hpos, ⟨w, h_le_hyp_9900, hw⟩, -⟩ := hU L Ω t hb N b
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hw
    simp [matrixLinearDef_900] at hw
    linarith
  refine ⟨w, hw0, fun b' hb' hs => ?_⟩
  rw [hs w h_le_hyp_9900, hb'] at hw
  simp [matrixLinearDef_900] at hw
  linarith

end Arithmetic2.CoreArithmeticNs3662
