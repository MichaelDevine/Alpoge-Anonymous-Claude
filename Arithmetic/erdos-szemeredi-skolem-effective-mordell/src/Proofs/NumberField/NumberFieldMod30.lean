module
public import Proofs.NumberField.NumberFieldPlaceFinrank45

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

theorem aux_lem_30123 : numberFieldDef_86 := by
  intro K _ _ n q L hn hnq hL j
  have hs : Function.Injective fun i : Fin n =>
      Equiv.swap (Fin.castLE hnq ⟨0, hn⟩) j (Fin.castLE hnq i) :=
    (Equiv.injective _).comp (Fin.castLE_injective hnq)
  have h := (hL _ hs).ne_zero ⟨0, hn⟩
  simpa using h

end aux_sym_5167.AuxNs191.AuxNs380
