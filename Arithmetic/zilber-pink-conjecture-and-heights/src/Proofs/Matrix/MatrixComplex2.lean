module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly56
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly26
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

theorem aux_lem_10455 {g M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) : auxDef_1692 g M :=
  ⟨aux_lem_4097 hL, aux_lem_30640 hL, aux_lem_2139 g M,
    aux_lem_24108 hL, aux_lem_17225 hL.aux_sym_233⟩

theorem aux_lem_31681 (h : auxDef_358) : auxDef_8410 := by
  intro g
  obtain ⟨c, M₀, h_step_7816⟩ := aux_le_lem_2818 h g
  exact ⟨M₀, fun M hM hle h4 => aux_lem_10455 (h_step_7816 M hle hM h4)⟩

end aux_sym_5167.aux_sym_6953
