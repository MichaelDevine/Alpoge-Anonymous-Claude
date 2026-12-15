module
public import Proofs.AbelianHeights.PrimeSpectrumFin

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_7962 : IsPrimeSpectrumInjEqPred2 := by
  intro g L K _ _ _ _ m w ℓ h
  unfold AbelianHeightsNs168.PrimeSpectrumInjPrimeSpectrumStruct
  refine le_iInf fun L' => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun K' =>
    le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ =>
    le_iInf fun _ => le_iInf fun w' => le_iInf fun hinj => le_iInf fun hadj =>
    le_iInf fun h_step_hyp_28640 => ?_
  obtain ⟨O, h1, h2, h3⟩ := h L' K' w' hinj hadj h_step_hyp_28640
  refine le_iSup_of_le O (le_iSup_of_le h1 (le_iSup_of_le h2 ?_))
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (h3 t ht)

end Arithmetic2.AbelianHeights
