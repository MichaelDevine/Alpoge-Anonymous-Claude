import Proofs.Measure.MeasureIntegralGaloisEq8
import Proofs.NumberField.NumberFieldMod52
import Proofs.General.AuxLemmas1651

theorem AuxNs485.aux_lem_684 (H : AuxNs288.AuxNs327) : AuxNs3007.AuxNs4553 := ⟨⟨1 / 2, one_half_pos, fun K _ _ =>
  let ⟨Z, a, b, c⟩ := H.fld_1644 K
  ⟨Z, a.differentiableOn, b, fun s h z => by have := c s (by linarith) z; linarith⟩⟩, AuxNs485.aux_lem_14386 (AuxNs288.aux_lem_3469 H)⟩
theorem AuxNs485.both : AuxNs3007.AuxNs4553 := AuxNs485.aux_lem_684 AuxNs288.aux_sym_340.aux_lem_31986
