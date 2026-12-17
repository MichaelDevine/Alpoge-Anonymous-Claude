module
public import Proofs.NumberField.NumberFieldPlaceFinrank48

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

theorem aux_lem_11454 : auxDef_2759 := by
  intro hB K _ _ a i
  rw [hB.1 K (a ^ i), hB.1 K a, Height.logHeight₁_zpow, Nat.cast_natAbs,
     Int.cast_abs, mul_div_assoc]

end aux_sym_5167.AuxNs191.AuxNs380
