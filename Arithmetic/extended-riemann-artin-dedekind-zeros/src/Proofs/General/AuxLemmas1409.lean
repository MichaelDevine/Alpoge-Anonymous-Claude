module

public import Proofs.WittVector.WittPrimeFilter3
public import Proofs.ZMod.ZmodPrimeNnrealDefs3

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs4096

theorem aux_lem_11715 : auxDef_6100 := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
